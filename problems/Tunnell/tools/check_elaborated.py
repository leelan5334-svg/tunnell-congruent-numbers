"""Compare the two proof terms with propositions elaborated under Mathlib alone.

By default this is a read-only reconstruction check. With --lean, compile a
fresh baseline, a separate copy of the actual result, then a Lean proof of
each baseline proposition by direct application of the corresponding result.
Only the last process can see both freshly built objects.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TEMPLATE_PINS = {'odd': 'b5d626ff3cf5ca6ba4b9e97157c1560661f6879ca82eb561d80ae2510e26c9e2', 'even': '948c9cc821593612695cab93a94217806a1ec1c3d222f81bb12f13dd0d6409aa'}
BASE = "audit/FrozenBaseline.lean"
TARGET = "standalone/TunnellBoth.lean"
PROBE = "audit/ElaboratedTargets.lean"
REPORT = ROOT / "verification/elaborated-434.txt"
SIDES = ("odd", "even")
NS = "Conjectures.MathEncyclopedia.TunnellConverse"
EXPECTED = [NS + side.title() for side in SIDES]
CHECKED = ["TunnellElaboratedTargets." + side for side in SIDES]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FINAL = "PASS both fresh proof terms inhabit the original Mathlib-only propositions."


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return sha256(data).hexdigest()


def render():
    baseline = ["import Mathlib", "",
                "/- Original statement expressions. No project, solver or BSD imports. -/", ""]
    test = ["import audit.FrozenBaseline", "import standalone.TunnellBoth", "",
            "/- The expected types were elaborated in the separate Mathlib-only module. -/", ""]
    proof = (ROOT / TARGET).read_text(encoding="utf8")
    for i, side in enumerate(SIDES):
        rel = f"templates/prepare_{side}.json"
        raw = (ROOT / rel).read_bytes()
        require(sha(raw) == TEMPLATE_PINS[side], "Changed template " + side)
        data = json.loads(raw)
        gap = data["gap"]
        name = EXPECTED[i]
        require(gap["module"] == name and gap["assumptions"] == [] and gap["imports"] == []
                and gap["depends_on"] == [], "Unexpected assumptions " + side)
        statement = gap["statement"]
        header = f"theorem {name} : ({statement}) := by\n"
        require(data["template"] == "import Mathlib\n\n" + header + "  sorry\n",
                "Original expression differs from template " + side)
        body = f"  exact ({NS}Odd.both_goals_of_lower OAI.NumberTheory.BSD.RADCOM.lower).{i+1}\n"
        require(proof.count(header + body) == 1, "Review proof application " + side)
        prop = f"TunnellFrozenBaseline.{side}Goal"
        baseline += [f"def {prop} : Prop := ({statement})", ""]
        test += [f"theorem {CHECKED[i]} : {prop} :=", "  " + name, ""]
    test.extend("#print axioms " + name for name in CHECKED)
    test.append("")
    return {BASE: "\n".join(baseline).encode(), PROBE: "\n".join(test).encode()}


def check_sources():
    files = render()
    for name, data in files.items():
        require((ROOT / name).read_bytes() == data, "Review regenerated " + name)
    lines = ["PASS exact reconstruction from both original templates.",
             "PASS only Mathlib is imported by the baseline. The probe directly applies both results."]
    for name in (BASE, TARGET, PROBE):
        lines.append("Source SHA256 " + sha((ROOT / name).read_bytes()) + "  " + name)
    return "\n".join(lines) + "\n"


def check_axioms(text, names):
    found = re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", text)
    require(sorted(name for name, _ in found) == sorted(names), "Missing or unexpected theorem reports")
    for name, values in found:
        require({s.strip() for s in values.split(",")} == ALLOWED, "Unexpected axioms for " + name)


def verify_report(text=None):
    """Validate an existing report offline. This does not start Lean."""
    if text is None:
        text = REPORT.read_text(encoding="utf8")
    require(text.startswith(check_sources()) and text.endswith(FINAL + "\n"), "Elaborated result summary")
    for token in ("version 4.34.1,", "5045d0056413266e57c625dcd7c365b10e377c52",
                  "Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612",
                  "OpenAI math 25d68c071b4859f800ddbe07a3d51f37830104d2"):
        require(token in text, "Unexpected Lean or library pin " + token)
    for name in (BASE, TARGET, PROBE):
        require(text.count("Strict Lean check " + name + " exit 0\n") == 1, "Missing build " + name)
    require(all(w not in text for w in ("sorryAx", "error:", "warning:")), "Diagnostic in result log")
    check_axioms(text, EXPECTED + CHECKED)
    return text


def run(threads):
    import build_434 as b
    version, env = b.paths()
    log = [check_sources(), version + "\n", "Mathlib " + b.MATH_REV + "\n",
           "OpenAI math " + b.OAI_REV + "\n"]
    paths = [Path(p).resolve() for p in env["LEAN_PATH"].split(os.pathsep) if p]
    libraries = [p for p in paths if p not in (b.OUT, b.OAI_OUT)]
    mathlib = (b.MATH / ".lake/build/lib/lean").resolve()
    require(libraries and libraries[0] == mathlib and (mathlib / "Mathlib.olean").is_file(),
            "Unexpected Mathlib search path")
    allowed = {mathlib, *((pkg / ".lake/build/lib/lean").resolve()
                          for pkg in (b.MATH / ".lake/packages").iterdir() if pkg.is_dir())}
    require(set(libraries) <= allowed, "Unexpected dependency in the baseline search path")

    def compile_one(name, destination, search_path, expected):
        process_env = env.copy()
        process_env["LEAN_PATH"] = os.pathsep.join(map(str, search_path))
        obj = (destination / name).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        require(not obj.exists(), "Expected an empty temporary object path")
        cmd = [str(b.LEAN), "-j" + str(threads), "-s65536", "-DwarningAsError=true",
               "-o", str(obj), name]
        proc = subprocess.run(cmd, cwd=ROOT, env=process_env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        text = proc.stdout.decode("utf8").replace("\r\n", "\n")
        if proc.returncode or not obj.is_file() or not obj.stat().st_size:
            raise RuntimeError(f"Lean failed on {name} (exit {proc.returncode})\n{text[:5000]}")
        check_axioms(text, expected)
        log.extend([text, "Strict Lean check " + name + " exit 0\n"])

    tmp = ROOT / ".build"
    tmp.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=tmp, prefix="elaborated-434-") as work:
        root = Path(work)
        baseline, result = root / "baseline", root / "result"
        compile_one(BASE, baseline, libraries, [])
        compile_one(TARGET, result, paths, EXPECTED)
        compile_one(PROBE, root / "probe", [baseline, result, *paths], CHECKED)
    return verify_report("".join(log) + FINAL + "\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true", help="Compile all three files in isolated processes")
    ap.add_argument("--threads", type=int, default=2)
    ap.add_argument("--report", type=Path, help="Output report for --lean only")
    args = ap.parse_args()
    if args.threads < 1 or (args.report is not None and not args.lean):
        ap.error("Use positive thread counts and request --report only with --lean.")
    initial = check_sources()
    if not args.lean:
        print(initial + "Source-only check. No type checking was run.", end="\n")
        return
    output = run(args.threads)
    report = args.report or (ROOT / ".build/elaborated-review.txt")
    report.parent.mkdir(exist_ok=True, parents=True)
    report.write_bytes(output.encode())
    print(output, end="")


if __name__ == "__main__":
    main()

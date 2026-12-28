"""Offline check of the portable bounded Tunnell package.

The default rechecks the manifest, recorded evidence and all exact fractions.
Use --lean in a matching Mathlib environment for a fresh proof check.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile
import area_lookup

ROOT=Path(__file__).resolve().parent.parent
V=ROOT/"verification"
MODULES=["standalone.Witness","standalone.PackedCounts","standalone.FiniteCriterion",
         "audit.FiniteTenThousand","standalone.TableFactor","standalone.TableChunks",
         "standalone.CertifiedTable","audit.TableTenThousand"]
REPLAY="audit/ReplayProject.lean"
RUN="audit/CheckTableOutputs.lean"
PINS={"436":("4.36.0","611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","fc4f59e577feb1a4956671bc04ac18aaaf8cd842"),
      "434":("4.34.1","5045d0056413266e57c625dcd7c365b10e377c52","d13f23b723b8a846827a245b89c10fc7d3f11612")}
ALLOWED={"propext","Classical.choice","Quot.sound"}

def require(value,msg):
    if not value:
        raise ValueError(msg)

def digest(raw):
    return sha256(raw).hexdigest()

def names(text):
    return re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]+)\]",text)

def sources():
    return [m.replace(".","/")+".lean" for m in MODULES]

def archive_members():
    """Paths read directly from the full project to form the portable bundle."""
    base=sources()+[RUN,REPLAY,"tools/check_table_bundle.py","tools/area_lookup.py",
        "verification/counts-10000.tsv","verification/complete-areas.tsv.gz","verification/area-lookup.txt",
        "verification/complete-areas.txt","notes/TABLE_README.md","templates/prepare_odd.json",
        "templates/prepare_even.json"]
    return base+["verification/"+t+"-"+v+".txt" for t in ("finite","table","replay-table")
                 for v in ("434","436")]

def fractions():
    table=area_lookup.load_catalog()
    def exact(s):
        q=Fraction(s)
        return f"{q.numerator}/{q.denominator}"
    rows=[]
    for n in range(10002):
        items=[exact(t) for t in table.entries[n][5:8]] if n in table.entries else ["-"]*3
        rows.append(str(n)+"\t"+"\t".join(items)+"\n")
    return "".join(rows).encode()

def manifest():
    f=ROOT/"SHA256SUMS.txt"
    require(f.is_file(),"Run inside the unpacked portable bundle")
    required=sorted(archive_members()+["lean-toolchain","lakefile.toml","README.md"])
    require(len(set(required))==len(required)==28,"Invalid expected file list")
    require(not f.is_symlink() and f.resolve()==f,"Unexpected manifest path")
    rows=f.read_bytes().decode("utf8").splitlines(keepends=True)
    require(len(rows)==len(required),"Incomplete file list")
    for row,member in zip(rows,required,strict=True):
        path=ROOT/member
        require(not path.is_symlink() and path.resolve()==path and path.is_file(),member)
        require(row==digest(path.read_bytes())+"  "+member+"\n","Manifest mismatch "+member)
    print("PASS manifest",len(required),"files.",flush=True)

def validate_axioms(text,want):
    parsed=names(text)
    require(sorted(n for n,_ in parsed)==sorted(want),"Theorem list")
    for n,axs in parsed:
        require(set(a.strip() for a in axs.split(","))<=ALLOWED,"Axioms "+n)

def inspect():
    manifest()
    require(area_lookup.self_test()==(V/"area-lookup.txt").read_text("utf8"),"Lookup self-test")
    expected=fractions()
    print("PASS all 5742 rational triangles, 4258 reduced count mismatches and boundary tests.",flush=True)
    logs={}
    order=digest(("\n".join(MODULES)+"\n").encode())
    for key,(version,lean,math) in PINS.items():
        parts=[(V/(kind+"-"+key+".txt")).read_text("utf8") for kind in ("finite","table")]
        replay=(V/("replay-table-"+key+".txt")).read_text("utf8")
        for s in [*parts,replay]:
            require("version "+version+"," in s and lean in s and math in s and
                    not any(msg in s for msg in ("error:","warning:","sorryAx")),"Build "+key)
        log="".join(parts)
        for name in sources()+[RUN]:
            require("Source SHA256 "+digest((ROOT/name).read_bytes())+"  "+name in log,name)
        require("Output SHA256 "+digest(expected) in log,"Executable output")
        declared=[]
        for name in sources():
            declared+=re.findall(r"(?m)^#print axioms (\S+)",(ROOT/name).read_text("utf8"))
        validate_axioms(log,declared)
        require("Replay source SHA256 "+digest((ROOT/REPLAY).read_bytes()) in replay and
                "Module list SHA256 "+order in replay and "PASS kernel replay on Mathlib. Modules 8," in replay and
                "PASS direct kernel dependency walk" in replay and "theorems skipped 0, new axioms 0." in replay,
                "Replay "+key)
        logs[key]=declared
        print("PASS recorded proof checks in Lean",version,"and 10002 exact outputs.",flush=True)
    return expected,logs

def fresh(lean,threads):
    expected,proofs=inspect()
    version=subprocess.check_output([lean,"--version"],encoding="utf8")
    key=next((k for k,(_,pin,_) in PINS.items() if pin in version),None)
    require(key is not None,"Unsupported Lean compiler")
    paths=[Path(s).resolve() for s in os.environ.get("LEAN_PATH","").split(os.pathsep) if s]
    paths=[p for p in paths if p.is_dir() and not (p/"standalone").exists() and not (p/"audit").exists()]
    math=next((p for p in paths if (p/"Mathlib.olean").is_file()),None)
    require(math is not None,"Use lake env with the pinned Mathlib cache")
    repo=next((p for p in math.parents if (p/".git").exists()),None)
    require(repo is not None and subprocess.check_output(["git","-C",str(repo),"rev-parse","HEAD"],
            encoding="utf8").strip()==PINS[key][2],"Wrong Mathlib checkout")
    cache=ROOT/".build"
    cache.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=cache,prefix="bounded-") as tmp:
        out=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,*paths])))
        def run(args):
            proc=subprocess.run([lean,"-j"+str(threads),"-s65536","-DwarningAsError=true",*args],
                                cwd=ROOT,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            text=proc.stdout.decode("utf8").replace("\r\n","\n")
            if proc.returncode:
                raise RuntimeError(text[-2600:]+" Lean exit "+str(proc.returncode))
            return text
        logs=[]
        for name in sources():
            target=(out/name).with_suffix(".olean")
            target.parent.mkdir(exist_ok=True,parents=True)
            logs.append(run(["-o",str(target),name]))
            require(target.is_file() and target.stat().st_size,name)
            print("PASS strict compilation",name,flush=True)
        validate_axioms("".join(logs),proofs[key])
        require(run(["--run",RUN]).encode()==expected,"Rational outputs")
        names_file=out/"modules"
        names_file.write_bytes(("\n".join(MODULES)+"\n").encode())
        replay=run(["--run",REPLAY,str(names_file)])
        require("PASS kernel replay on Mathlib. Modules 8," in replay and
                "PASS direct kernel dependency walk" in replay and "theorems skipped 0, new axioms 0." in replay,
                "Kernel replay")
        print("PASS verified exact outputs from 0 through 10001.")
        print(replay,end="")

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",action="store_true")
    parser.add_argument("--executable",default="lean")
    parser.add_argument("--threads",type=int,default=2)
    args=parser.parse_args()
    if args.threads<1:
        parser.error("Positive thread count required")
    if args.lean:
        fresh(args.executable,args.threads)
    else:
        inspect()

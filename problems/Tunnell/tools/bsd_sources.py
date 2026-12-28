"""Extract only the pinned public OAI modules built for BSD, checking every Git blob.

Uses a pre-fetched Git tree and MIT's reference build log. No network operations.
The log only proposes file names. Each body must match the pinned Git commit.
"""
import argparse, hashlib, json, os, re, subprocess
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent.parent
SNAP = Path(os.environ.get("TUNNELL_434",
            ROOT/".runtime/tunnell434")).resolve()
WORK = ROOT / ".build/bsd434"
REV = "25d68c071b4859f800ddbe07a3d51f37830104d2"
MODULES = ROOT / "compatibility/bsd-modules.txt"
MODULES_SHA = "bd86e0954bf91c56c838a0f2a3b34f6c7d3a1b8ce939f76cfe2dbca2e3e5606c"

def plan(repo, log):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(repo), *args],
                                       env=dict(os.environ, GIT_NO_LAZY_FETCH="1"))
    if git("rev-parse", "HEAD").decode().strip() != REV:
        raise RuntimeError("Use the pinned OpenAI commit.")
    fields = git("ls-tree", "-rz", REV, "lean").decode().strip("\0").split("\0")
    tree = {s.split("\t")[1]:s.split("\t")[0].split()[-1] for s in fields
            if s.startswith("100644 blob ")}
    if log.is_file() and log != MODULES:
        names = re.findall(r"Built (OAI\S+)", log.read_text(encoding="utf8"))
    else:
        names = MODULES.read_text(encoding="utf8").splitlines()
    names = sorted(set(x for x in names if ":" not in x))
    if hashlib.sha256(("\n".join(names)+"\n").encode()).hexdigest() != MODULES_SHA:
        raise RuntimeError("Public reference module list changed")
    files = {"lean/" + x.replace(".", "/") + ".lean" for x in names if ":" not in x}
    if len(files) != 14694 or not files <= tree.keys():
        raise RuntimeError("Unexpected module list")
    files.update(["lean/lean-toolchain", "lean/lakefile.lean", "lean/lake-manifest.json",
                  "lean/LICENSE", "lean/ComparatorChallenges/BSD.lean"])
    if len(set(x.lower() for x in files)) != len(files):
        raise RuntimeError("Case-insensitive path collision")
    return {path:tree[path] for path in sorted(files)}

def extract(repo, files, out):
    out = out.resolve()
    nbytes=0
    with subprocess.Popen(["git", "-C", str(repo), "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, env=dict(os.environ, GIT_NO_LAZY_FETCH="1")) as p:
        for name, oid in files.items():
            path = (out / PurePosixPath(name).relative_to("lean")).resolve()
            if not path.is_relative_to(out) or path.is_symlink():
                raise RuntimeError("Unsafe path")
            p.stdin.write((oid + "\n").encode())
            p.stdin.flush()
            header = p.stdout.readline().split()
            if len(header)!=3 or header[1]!=b"blob":
                raise RuntimeError("Missing " + name + " " + oid)
            body = p.stdout.read(int(header[2]))
            if p.stdout.read(1)!=b"\n" or hashlib.sha1(b"blob "+header[2]+b"\0"+body).hexdigest()!=oid:
                raise RuntimeError("Incorrect object " + name)
            path.parent.mkdir(parents=True,exist_ok=True)
            if not path.exists() or path.read_bytes()!=body:
                path.write_bytes(body)
            nbytes+=len(body)
        p.stdin.close()
        if p.wait() != 0: raise RuntimeError("git cat-file failed")
    print("Verified and extracted", len(files), "files,",nbytes,"bytes")

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo",type=Path,default=SNAP / "oaigit")
    ap.add_argument("--out",type=Path,default=SNAP / "source")
    ap.add_argument("--log",type=Path,default=WORK / "mit-build.log")
    ap.add_argument("--plan-only",action="store_true")
    args=ap.parse_args()
    files=plan(args.repo,args.log)
    WORK.mkdir(exist_ok=True,parents=True)
    (WORK/"oids.json").write_bytes(json.dumps(files,ensure_ascii=False).encode())
    (WORK/"oids.txt").write_bytes(("\n".join(sorted(set(files.values())))+"\n").encode())
    print("Pinned public commit",REV)
    print(len(files),"blobs,",len(files)-5,"proof modules")
    if not args.plan_only:
        extract(args.repo,files,args.out)

if __name__=="__main__":
    main()

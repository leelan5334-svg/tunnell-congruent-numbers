"""Compile pinned public BSD sources or a separate copy of the Tunnell modules.

No network or global Lean changes. Use the exact Lean 4.34.1 and Mathlib
d13f23b7 checkout. No synthetic declarations or changes to external proofs.
The output directory is separate from the platform's Lean 4.36 cache.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import ctypes
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from collections import defaultdict, Counter
from graphlib import TopologicalSorter

ROOT = Path(__file__).resolve().parent.parent
BASE = Path(os.environ.get("TUNNELL_434",
            ROOT/".runtime/tunnell434")).resolve()
OUT = Path(os.environ.get("TUNNELL_434_OUT",ROOT/".build/obj434")).resolve()
LOG = ROOT / ".build/bsd434"
# Only external OAI objects may use a second volume. This optional setting
# never changes where the local library or standalone proof objects are written.
_SPLIT = LOG / "use-separate-oai-cache"
OAI_OUT = Path(os.environ.get("TUNNELL_434_BSD_OUT",
               BASE/"oai-objects" if _SPLIT.is_file() else OUT)).resolve()
MATH = BASE/"mathlib4"
MATH_REV = "d13f23b723b8a846827a245b89c10fc7d3f11612"
OAI_REV = "25d68c071b4859f800ddbe07a3d51f37830104d2"
TC = Path(os.environ.get("TUNNELL_434_TOOLCHAIN",BASE/"lean-4.34.1-windows")).resolve()
LEAN = TC/"bin"/("lean.exe" if os.name=="nt" else "lean")
NS = "Conjectures.MathEncyclopedia.TunnellConverseOdd"
RADCOM = "OAI.NumberTheory.BSD.RADCOM"
DEFAULT_TARGET = RADCOM
SRC_LOCAL = Path(os.environ.get("TUNNELL_434_PORT",ROOT/"local434")).resolve()
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|private|meta|protected)[ \t]+)*import[ \t]+(?:all[ \t]+)?([^\s-]+)")
OPTIONS = ["-DautoImplicit=false"]
LEGACY = ["-Dbackward.isDefEq.respectTransparency=false",
          "-Dbackward.inferInstanceAs.wrap.reuseSubInstances=false"]

def pathmod(key):
    return Path(*key.split(".")).with_suffix(".lean")

def object_root(key):
    return OAI_OUT if key.startswith("OAI.") else OUT

def paths():
    if subprocess.check_output(["git","-C",str(MATH),"rev-parse","HEAD"]).decode().strip()!=MATH_REV:
        raise RuntimeError("Wrong Mathlib source revision")
    version=subprocess.check_output([str(LEAN),"--version"],encoding="utf8").strip()
    if "version 4.34.1," not in version or "5045d0056413266e57c625dcd7c365b10e377c52" not in version:
        raise RuntimeError(version)
    libs=([OAI_OUT] if OAI_OUT!=OUT else [])+[OUT,MATH/".lake/build/lib/lean"]
    libs.extend(p/".lake/build/lib/lean" for p in sorted((MATH/".lake/packages").iterdir()) if p.is_dir())
    if not (MATH/".lake/build/lib/lean/Mathlib.olean").is_file():
        raise RuntimeError("Obtain the pinned Mathlib cache first")
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)),LEAN_SYSROOT=str(TC),
             PATH=str(TC/"bin")+os.pathsep+os.environ["PATH"])
    return version,env

def git_hash(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def graph_oai():
    from bsd_sources import plan
    repo=BASE/"oaigit"
    files=plan(repo,LOG/"mit-build.log")
    graph, hashes={},{}
    # Read the known blobs in a single offline batch. Recheck the actual
    # working copy separately immediately before each elaboration.
    with subprocess.Popen(["git","-C",str(repo),"cat-file","--batch"],
                          env=dict(os.environ,GIT_NO_LAZY_FETCH="1"),
                          stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
        for f,oid in files.items():
            if not f.startswith("lean/OAI/"): continue
            k=f[5:-5].replace("/",".")
            p.stdin.write(oid.encode()+b"\n")
            p.stdin.flush()
            head=p.stdout.readline().split()
            if len(head)!=3 or head[1]!=b"blob": raise RuntimeError("Git object not available: "+oid)
            body=p.stdout.read(int(head[2]))
            if p.stdout.read(1)!=b"\n" or git_hash(body)!=oid: raise RuntimeError("Git blob mismatch")
            imports=IMPORT.findall(body.decode("utf8"))
            if any(d.split(".")[0] not in ("OAI","Lean","Mathlib","Std","Init","Batteries") for d in imports):
                raise RuntimeError("Unknown dependency of "+k)
            graph[k]={s for s in imports if s.startswith("OAI.")}
            hashes[k]=oid
        p.stdin.close()
        if p.wait()!=0: raise RuntimeError("git cat-file failed")
    if len(graph)!=14694 or not set.union(*graph.values())<=graph.keys():
        raise RuntimeError("Unexpected OAI dependency graph")
    return BASE/"source",graph,hashes

def graph_local():
    g,h={},{}
    for path in (SRC_LOCAL/Path(*NS.split("."))).glob("*.lean"):
        s=path.read_bytes()
        k=NS+"."+path.stem
        g[k]={d for d in IMPORT.findall(s.decode()) if d.startswith(NS+".")}
        h[k]=git_hash(s)
    if not g: raise RuntimeError("Prepare local compatibility sources first")
    return SRC_LOCAL,g,h

def mem_ok():
    if os.name!="nt": return True
    stats=ctypes.create_string_buffer(64)
    ctypes.c_uint32.from_buffer(stats).value=64
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(stats): return False
    avail=lambda n:int.from_bytes(stats.raw[n:n+8],"little")
    return avail(16)>5*2**30 and avail(32)>8*2**30

def logline(*a):
    print(time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),*a,flush=True)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local",action="store_true")
    ap.add_argument("--jobs",type=int,default=5)
    ap.add_argument("--threads",type=int,default=2)
    ap.add_argument("--max-build",type=int,default=0)
    ap.add_argument("--stop-after-failures",type=int,default=10)
    ap.add_argument("--min-free-gib",type=float,default=6.0)
    ap.add_argument("--memory-wait",type=int,default=300,
                    help="Seconds to wait for the memory and disk reserves to recover")
    ap.add_argument("--force",action="store_true")
    ap.add_argument("--probe",type=Path)
    ap.add_argument("--report",type=Path,help="Save the results of a single --probe run")
    ap.add_argument("--strict",action="store_true")
    ap.add_argument("targets",nargs="*")
    opts=ap.parse_args()
    if opts.report and not opts.probe: ap.error("--report requires --probe")
    if opts.jobs<1 or opts.threads<1: ap.error("jobs and threads must be positive")
    st=time.monotonic()
    dest=OUT if opts.local or opts.probe else OAI_OUT
    dest.mkdir(parents=True,exist_ok=True)
    LOG.mkdir(parents=True,exist_ok=True)
    version,env=paths()
    logline(version,"Mathlib",MATH_REV)
    cmd=[str(LEAN),"-j"+str(opts.threads),"-s65536"]
    if opts.strict: cmd.append("-DwarningAsError=true")
    if opts.probe:
        test=opts.probe.resolve()
        pin=hashlib.sha256(test.read_bytes()).hexdigest()
        r=subprocess.run([*cmd,"-R",str(ROOT),str(test)],cwd=ROOT,env=env,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if hashlib.sha256(test.read_bytes()).hexdigest()!=pin:
            raise RuntimeError("Probe source changed during execution")
        lines=[f"Probe SHA256 {pin}  {test.name}",f"Probe warningAsError {opts.strict}",
               r.stdout.decode("utf8").replace("\r\n","\n").rstrip(),
               f"Probe {test.name} exit {r.returncode} elapsed {time.monotonic()-st:.2f}"]
        text="\n".join(lines)+"\n"
        print(text,end="",flush=True)
        if opts.report:
            opts.report.parent.mkdir(parents=True,exist_ok=True)
            opts.report.write_bytes((version+"\nMathlib "+MATH_REV+"\n"+text).encode())
        return r.returncode
    mode="local" if opts.local else "bsd"
    src,g,h=(graph_local if opts.local else graph_oai)()
    order=list(TopologicalSorter(g).static_order())
    if set(order)!=g.keys():raise RuntimeError("Missing module")
    targets=opts.targets or (["CountsCentral"] if opts.local else [DEFAULT_TARGET])
    need=set(NS+"."+x if opts.local and not x.startswith(NS+".") else x for x in targets)
    if not need<=g.keys(): raise RuntimeError("Bad target "+str(need-g.keys()))
    children=defaultdict(set)
    score=defaultdict(int)
    for x in reversed(order):
        if x not in need: continue
        for parent in g[x]:
            need.add(parent)
            children[parent].add(x)
            score[parent]=max(score[parent],score[x]+1)
    keys={}
    flags={}
    for x in order:
        if x not in need: continue
        args=[] if opts.local else OPTIONS+(LEGACY if x==RADCOM or x.startswith(RADCOM+".") else [])
        flags[x]=args
        objkey=[version,MATH_REV,h[x],opts.strict,args,[keys[y] for y in sorted(g[x])]]
        keys[x]=hashlib.sha256(json.dumps(objkey).encode()).hexdigest()
    index=LOG/(mode+"-build.jsonl")
    previous={}
    if index.is_file():
        for line in index.read_text("utf8").splitlines():
            try:
                z=json.loads(line)
            except json.JSONDecodeError:continue
            previous[z["name"]]=z
    def obj(x):return (dest/pathmod(x)).with_suffix(".olean")
    done,failed=set(),set()
    if not opts.force:
        for x in order:
            if x not in need:continue
            z=previous.get(x)
            if z and z["exit"]==0 and z["key"]==keys[x] and g[x]<=done and obj(x).is_file():
                done.add(x)
    cached=len(done)
    todo=need-done
    wait={k:len(g[k]-done) for k in todo}
    queue=[(-score[x],-len(children[x]),x) for x in todo if not wait[x]]
    heapq.heapify(queue)
    logline("Source",OAI_REV if not opts.local else str(src),"needed",len(need),"cached",cached,
            "initially ready",len(queue),"critical path",max(score.values(),default=0)+1)
    def compile_one(k):
        t=time.monotonic()
        rel=pathmod(k)
        if git_hash((src/rel).read_bytes())!=h[k]: raise RuntimeError("Modified source: "+k)
        o=obj(k)
        o.parent.mkdir(parents=True,exist_ok=True)
        r=subprocess.run([*cmd,*flags[k],"-o",str(o),rel.as_posix()],cwd=src,env=env,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        data=r.stdout.decode("utf8",errors="replace").replace("\r\n","\n")
        status=r.returncode
        if re.search(r"declaration uses .sorry.|declaration has sorry",data):status=91
        if data or status:
            (LOG/(k+".log")).write_bytes(data.encode())
        return dict(name=k,key=keys[k],source=h[k],exit=status,elapsed=round(time.monotonic()-t,3),
                    diagnostics=len(data),bytes=o.stat().st_size if o.is_file() else 0),data
    running={}
    scheduled=0
    last_ready=time.monotonic()
    why=None
    with index.open("a",encoding="utf8",newline="\n") as db,cf.ThreadPoolExecutor(max_workers=opts.jobs) as pool:
        while queue or running:
            if (LOG/(mode+".pause")).exists():why="local pause marker"
            space_ok=min(shutil.disk_usage(x).free for x in (LOG,dest))>=opts.min_free_gib*2**30
            if len(failed)>=opts.stop_after_failures:why="failure threshold"
            if opts.max_build and scheduled>=opts.max_build:why="batch limit"
            ctl=LOG/(mode+".workers")
            njobs=max(1,min(opts.jobs,int(ctl.read_text().strip()))) if ctl.exists() else opts.jobs
            while not why and queue and len(running)<njobs and space_ok and mem_ok():
                x=heapq.heappop(queue)[-1]
                running[pool.submit(compile_one,x)]=x
                scheduled+=1
                if opts.max_build and scheduled>=opts.max_build:why="batch limit"
            if not running:
                if not why and queue:
                    if time.monotonic()-last_ready < opts.memory_wait:
                        time.sleep(2)
                        continue
                    why="memory reserve" if space_ok else "disk reserve"
                break
            for job in cf.wait(running,return_when=cf.FIRST_COMPLETED)[0]:
                last_ready=time.monotonic()
                x=running.pop(job)
                item,data=job.result()
                db.write(json.dumps(item,separators=(",",":"))+"\n")
                db.flush()
                if item["exit"]==0:
                    done.add(x)
                    for y in children[x]:
                        wait[y]-=1
                        if wait[y]==0:heapq.heappush(queue,(-score[y],-len(children[y]),y))
                else:
                    failed.add(x)
                    logline("FAIL",x,item["exit"],data[:430])
                if len(done)-cached<6 or (len(done)-cached)%100==0 or opts.local:
                    logline("PROGRESS",len(done),"/",len(need),"elapsed",round(time.monotonic()-st,1),
                            "free GiB",round(shutil.disk_usage(dest).free/2**30,2),x,item["elapsed"])
    logline("Finished",len(done),"of",len(need),"failed",len(failed),"elapsed",round(time.monotonic()-st,1),
            "reason",why or "queue exhausted")
    if failed:logline("Failures",sorted(failed)[:40])
    return 0 if done==need else (3 if failed else 2)

if __name__=="__main__":sys.exit(main())

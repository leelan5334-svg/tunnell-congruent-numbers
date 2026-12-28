"""Check the Mathlib-only closure of the named supplementary results.

Use Lean 4.36.0 and the matching Mathlib build. No network or global writes.
The general Tunnell converse with an external rank theorem is checked separately.
"""
from pathlib import Path
from hashlib import sha256
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
import os, re, sys, subprocess, tempfile, argparse
R=Path(__file__).resolve().parents[1]
P=R/'problems/Tunnell'
LEAN='611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
MATH='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
TARGETS=('audit.DiscreteValues','audit.ValueFormula','standalone.ParityConsequences',
         'standalone.PrimeClasses','standalone.RemainingGoals','standalone.InfiniteTriangles',
         'standalone.UnboundedAreas','audit.TriangleSteps')
IMPORT=re.compile(r'(?m)^[ \t]*(?:(?:public|private|meta|protected)[ \t]+)*import[ \t]+(?:all[ \t]+)?([^\s-]+)')
def require(x,reason):
    if not x:raise RuntimeError(reason)
def source(name):
    return (P/'lean' if name.startswith('Conjectures.') else P)/Path(*name.split('.')).with_suffix('.lean')
def closure():
    graph={};todo=list(TARGETS)
    while todo:
        mod=todo.pop()
        if mod in graph:continue
        text=source(mod).read_text(encoding='utf8')
        deps=set(x for x in IMPORT.findall(text) if x.split('.')[0] not in {'Mathlib','Batteries','Lean','Init','Std','Aesop','Qq'})
        require(all(x.startswith(('Conjectures.MathEncyclopedia.TunnellConverseOdd.','standalone.','audit.')) for x in deps),(mod,deps))
        graph[mod]=sorted(deps);todo+=sorted(deps)
    return graph
def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--jobs',type=int,choices=range(1,5),default=1)
    a.add_argument('--graph-only',action='store_true')
    opts=a.parse_args(); graph=closure()
    print('Local import closure:',len(graph),'files.',flush=True)
    if opts.graph_only:return
    cache=Path(os.getenv('PREP_LEAN_PROJECT',P/'lean')).resolve()
    pkg=cache/'.lake/packages'
    rev=subprocess.check_output(['git','-C',pkg/'mathlib','rev-parse','HEAD'],text=True).strip()
    require(rev==MATH,'wrong Mathlib revision')
    libs=[path/'.lake/build/lib/lean' for path in sorted(pkg.iterdir()) if path.is_dir() and (path/'.lake/build/lib/lean').is_dir() and path.name in ('mathlib','batteries','Cli','Qq','aesop','proofwidgets','LeanSearchClient','importGraph','plausible')]
    binary=Path(os.getenv('REPLAY_BIN',Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin'))/('lean.exe' if os.name=='nt' else 'lean')
    version=subprocess.check_output([binary,'--version'],text=True)
    require(LEAN in version,'wrong Lean release')
    parent=R/'.build';parent.mkdir(exist_ok=True)
    out=Path(tempfile.mkdtemp(prefix='supplement-',dir=parent))
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out]+libs)))
    for key in ('LEAN_SYSROOT','LEAN_SRC_PATH'):env.pop(key,None)
    print('Lean',LEAN,'Mathlib',MATH,flush=True)
    def build(mod):
        f=source(mod); base=P/'lean' if mod.startswith('Conjectures.') else P
        dest=out/Path(*mod.split('.')).with_suffix('.olean')
        dest.parent.mkdir(exist_ok=True,parents=True)
        args=[str(binary),'-j2','-s65536','-DwarningAsError=true','-o',str(dest),str(f.relative_to(base))]
        p=subprocess.run(args,cwd=base,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log=p.stdout.decode('utf8',errors='replace')
        require(not p.returncode and not re.search(r'\bsorryAx\b|declaration uses .sorry.|error:',log),(mod,log[-1600:]))
        for value in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log):
            require(set(x.strip() for x in value.split(','))<={'Classical.choice','Quot.sound','propext'},(mod,value))
        return sha256(f.read_bytes()).hexdigest(),[s for s in log.splitlines() if 'depends on axioms' in s or 'does not depend on' in s]
    schedule=TopologicalSorter(graph);schedule.prepare();pending={};done=0
    with ThreadPoolExecutor(max_workers=opts.jobs) as pool:
        while schedule.is_active():
            for mod in sorted(schedule.get_ready()):pending[pool.submit(build,mod)]=mod
            ready,_=wait(pending,return_when=FIRST_COMPLETED)
            for job in ready:
                mod=pending.pop(job);h,notes=job.result();done+=1
                print('PASS',done,'of',len(graph),h,mod,flush=True)
                if mod in TARGETS:
                    for txt in notes:print(txt)
                schedule.done(mod)
    require(done==len(graph),'incomplete')
    print('PASS',len(TARGETS),'supplementary targets compiled from source without the external BSD project.')
if __name__=='__main__':main()

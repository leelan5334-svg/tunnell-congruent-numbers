"""Offline file integrity, relative links and a mathematical smoke test. No network."""
from pathlib import Path, PurePosixPath
import sys, os, hashlib, re, subprocess, unicodedata
from urllib.parse import unquote
ROOT=Path(__file__).resolve().parents[1]
def ensure(t,what):
    if not t:raise ValueError(what)
def digest(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def links(text):
    # Exclude fenced code and display math, then check the inline destinations.
    for block in re.split(r'(?ms)^~~~[^\n]*\n.*?^~~~\s*$|^\x60\x60\x60[^\n]*\n.*?^\x60\x60\x60\s*$|\$\$.*?\$\$',text):
        for url in re.findall(r'!?\[[^\]\n]*\]\(([^()\n]+)\)',block):
            if url.startswith(('#','https://','http://','mailto:','ftp://')):continue
            yield unquote(url.split('#')[0])
def main():
    if not __debug__:raise SystemExit('Run with Python assertions enabled')
    files=set();seen=set();link_count=0
    for line in (ROOT/'MANIFEST.sha256').read_text(encoding='utf-8').splitlines():
        expected,rel=line.split('  ',1)
        safe=PurePosixPath(rel);key=unicodedata.normalize('NFC',rel.casefold())
        ensure(key not in seen and safe.as_posix()==rel and not safe.is_absolute() and not set(safe.parts)&{'.git','..','.build','.lake','.runtime'} and '\\' not in rel and ':' not in rel,rel)
        seen.add(key)
        p=ROOT/safe
        ensure(p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(ROOT),rel)
        ensure(digest(p)==expected,'checksum '+rel)
        files.add(p)
    dirs={q for p in files for q in p.parents if q.is_relative_to(ROOT)}
    for p in sorted(files):
        if p.suffix=='.pdf':ensure(p.read_bytes()[:5]==b'%PDF-' and b'%%EOF' in p.read_bytes()[-90:],p)
        if p.suffix!='.md':continue
        for url in links(p.read_text(encoding='utf8')):
            x=(p.parent/url).resolve()
            ensure(x in dirs or x in files or x==ROOT/'MANIFEST.sha256',f'Unresolved link: {p.relative_to(ROOT)} -> {url}')
            link_count+=1
    print(f'PASS {len(files)} SHA-256 entries, {link_count} local links.',flush=True)
    subprocess.run([sys.executable,'-B','-X','utf8',str(ROOT/'tools/examples.py')],cwd=ROOT,check=True)
    print('PASS offline review. This command does not compile Lean or decide priority.')
if __name__=='__main__':main()

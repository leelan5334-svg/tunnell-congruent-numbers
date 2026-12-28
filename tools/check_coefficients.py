"""Recompute the signed coefficients for every squarefree m <= 10^6 using packed additions.
Only the Python standard library is needed. No Lean or rank theorem is used here.
"""
from pathlib import Path
from array import array
from math import isqrt
from collections import Counter
import csv,gzip,sys
P=Path(__file__).resolve().parents[1]/'problems/Tunnell'
N=10**6
def require(x,msg):
    if not x:raise ValueError(msg)

def packed_forms(d,max_p):
    # We need odd exponents p only, so y is odd. Index s means p = 2s+1.
    # Each coefficient is below the total number of triples in the bounding box.
    X=isqrt(max_p//d);Y=isqrt(max_p);Z=isqrt(max_p//8)
    require((2*X+1)*(2*Y+1)*(2*Z+1)<2**32,'use wider slots')
    size=(max_p+1)//2
    buf=array('I',[0])*size
    require(buf.itemsize==4,'requires 32-bit unsigned int')
    for x in range(X+1):
        u=d*x*x
        for y in range(1,isqrt(max_p-u)+1,2):
            buf[(u+y*y)//2]+=4 if x else 2
    if sys.byteorder!='little':buf.byteswap()
    data=int.from_bytes(buf.tobytes(),'little')
    even=data;odd=0
    for z in range(1,Z+1):
        # 8*z*z advances 4*z*z odd positions. Two signs of z.
        term=data << (32*4*z*z+1)
        if z%2:odd+=term
        else:even+=term
    def unpack(v):
        raw=array('I')
        raw.frombytes((v&((1<<(size*32))-1)).to_bytes(size*4,'little'))
        if sys.byteorder!='little':raw.byteswap()
        return raw
    return unpack(even),unpack(odd)
def main():
    forms={1:packed_forms(2,N),0:packed_forms(4,N//2)}
    def reps(m):
        if m%4==0:raise ValueError('reduce the square factor')
        k=(m if m%2 else m//2)//2
        e,o=forms[m%2]
        return e[k],e[k]+o[k]
    free=bytearray([1])*(N+1);free[0]=0
    primes=bytearray([1])*(N+1);primes[:2]=b'\0\0'
    for a in range(2,isqrt(N)+1):
        if not primes[a]:continue
        primes[a*a::a]=b'\0'*((N-a*a)//a+1)
        free[a*a::a*a]=b'\0'*(N//(a*a))
    table=memoryview(gzip.decompress((P/'verification/normalized-values.bin.gz').read_bytes())).cast('b')
    require(len(table)==N+1,'table length')
    pop=Counter()
    for m,w in enumerate(table):
        if not free[m]:
            require(w==-128,('square marker',m));continue
        a,b=reps(m);u=2 if m<=2 else 4
        require(2*a-b==w*u and w!=-128,('coefficient',m))
        pop[0 if not w else 1]+=1
        pop['first']+=abs(w)==1
    require((pop[0],pop[1],pop['first'])==(332712,275214,4156),pop)
    print('PASS 607926 squarefree coefficients. Zeros',pop[0],'positive levels',pop[1],'unit absolute coefficients',pop['first'])
    known=set()
    with (P/'bounded/verification/counts-10000.tsv').open(encoding='ascii') as f:
        for row in csv.DictReader(f,delimiter='\t'):
            n=int(row['n'])
            if not n:continue
            m=int(row['squarefree_part']);s=int(row['scale'])
            require(n==s*s*m and free[m] and s>0 and n not in known,n);known.add(n)
            require((int(row['T1']),int(row['T2']))==reps(m),n)
    require(known==set(range(1,10001)),'coverage')
    print('PASS all 10000 bounded input factorizations and count pairs.')
    expect={}
    for p in range(2,N+1):
        if not primes[p]:continue
        if p%8==3:
            expect[p]=p
            if p>3 and 3*p<=N:expect[3*p]=p
        if p%8==5 and 2*p<=N:expect[2*p]=p
    check={}
    with gzip.open(P/'verification/prime-counts.tsv.gz','rt',encoding='ascii') as f:
        for row in csv.DictReader(f,delimiter='\t'):
            n,p,t1,a,t2,b=map(int,(row[key] for key in ('n','p','t1','T1','t2','T2')))
            require(n not in check and (a,b)==reps(n) and (t1,t2)==((32,8) if n%2 else (64,16)),n)
            if n==3*p:require((2*a-b)%16==8,n)
            else:require(a%8==b%8==4,n)
            check[n]=p
    require(check==expect and len(check)==37224,'prime families')
    print('PASS all 37224 prime-family rows and the three modular obstructions.')
if __name__=='__main__':main()

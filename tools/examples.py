"""复算总览里的例子及其转录。只用标准库，不代替一般定理的证明。"""
from pathlib import Path
from fractions import Fraction as F
from math import ceil, isqrt, log, sqrt
from itertools import combinations, permutations
import re, json, gzip, csv

HERE=Path(__file__).resolve().parents[1]
P=HERE/'problems'
src=(HERE/'RESULTS.md').read_text(encoding='utf8')
if not __debug__:raise SystemExit('Run without -O')

# 重新枚举四个二次型，计及正负号。独立约去面积中的平方因子。
def reps(a,b,c):
    out=[0]*10001
    def values(coef,n):
        for i in range(isqrt(n//coef)+1):yield coef*i*i,1 if i==0 else 2
    for u,wu in values(c,10000):
        for v,wv in values(a,10000-u):
            for w,ww in values(b,10000-u-v):
                out[u+v+w]+=wu*wv*ww
    return out
odd=(reps(2,1,32),reps(2,1,8))
even=(reps(8,2,64),reps(8,2,16))
assert (even[0][24],even[1][24])==(0,8)
def core(n):
    for d in range(isqrt(n),0,-1):
        if n%(d*d)==0:return n//(d*d)
def passes(n):
    m=core(n)
    hi,lo=(odd if m%2 else even)
    return 2*hi[m]==lo[m]
passed={n for n in range(1,10001) if passes(n)}
seen=set()
with gzip.open(P/'Tunnell/bounded/verification/complete-areas.tsv.gz','rt',encoding='ascii') as f:
    for row in csv.DictReader(f,delimiter='\t'):
        n=int(row['n'])
        assert n not in seen
        a,b,c=(F(row[k]) for k in 'abc')
        assert min(a,b,c)>0 and a*a+b*b==c*c and a*b==2*n
        seen.add(n)
assert seen==passed and len(seen)==5742
print('同余数   独立枚举 4 个二次型，约去平方因子，1 至 10000 中 5742 个通过。逐一核对边长、勾股关系与面积，结果完全相同。')

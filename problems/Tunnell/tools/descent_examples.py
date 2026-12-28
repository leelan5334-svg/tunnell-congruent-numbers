"""Convert existing triangle witnesses to and from two quadratic equations.

Uses exact integers and fractions. This cross-check never attempts to infer a
missing witness from congruence tests or from a timeout.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from hashlib import sha256
import itertools
import json
from math import gcd, isqrt, prod

import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"bounded/tools"))
from area_lookup import AREA_SHA, COUNT_SHA, LIMIT, V, load_catalog, require

REPORT = Path(__file__).resolve().parents[1] / "verification/descent-examples.txt"


def primitive_pair(a, b, c):
    q = b / (a + c)
    u, v = q.numerator, q.denominator
    require(0 < u < v and gcd(u, v) == 1, "Invalid rational parameter")
    if (u + v) % 2 == 0:
        u, v = (v-u)//2, (v+u)//2
    require(0 < u < v and (u + v) % 2 and gcd(u, v) == 1, "Orientation")
    return u, v


def small_primes(n):
    primes = []
    k = 2
    while k*k <= n:
        if n % k == 0:
            primes.append(k)
            n //= k
            require(n % k != 0, "Expected squarefree part")
        k += 1
    if n > 1:
        primes.append(n)
    return primes


def to_sides(m, coeff, roots):
    require(len(coeff) == len(roots) == 4 and min(*coeff, *roots) > 0 and
            prod(coeff) == m, "Invalid partition or roots")
    u, v, minus, plus = (d*t*t for d, t in zip(coeff, roots, strict=True))
    require(gcd(u, v) == 1 and (u + v) % 2 == 1 and
            v == u + minus and v + u == plus, "Invalid quadratic equations")
    # uv(v-u)(v+u) = m (xyzw)^2. The reciprocal of xyzw rescales the sides.
    s = prod(roots)
    t = tuple(Fraction(k, s) for k in (v*v-u*u, 2*u*v, v*v+u*u))
    a, b, c = t
    require(min(t) > 0 and a*a+b*b == c*c and a*b == 2*m, "Invalid triangle")
    return t


def example(n, data):
    require(1 <= n <= LIMIT, f"Use n between 1 and {LIMIT}")
    scale, m, _, count1, _, count2 = data.counts[n]
    require(scale*scale*m == n, "Wrong squarefree part")
    if 2*count1 != count2:
        require(n not in data.entries, "Unexpected positive row")
        return dict(n=n, core=m, status="count_mismatch", counts=[count1, count2])
    original = tuple(Fraction(x) for x in data.entries[n][5:8])
    a, b, c = original
    require(a*a+b*b == c*c and a*b == 2*n and min(original) > 0, "Initial triangle")
    u, v = primitive_pair(a, b, c)
    factors = u, v, v-u, v+u
    require(all(gcd(i, j) == 1 for i, j in itertools.combinations(factors, 2)), "Shared primes")
    coeff = [gcd(k, m) for k in factors]
    roots = [isqrt(k//d) for k, d in zip(factors, coeff, strict=True)]
    require(all(k == d*r*r for k,d,r in zip(factors,coeff,roots,strict=True)), "Square quotient")
    back = tuple(k*scale for k in to_sides(m, coeff, roots))
    require(sorted(back[:2]) == sorted(original[:2]) and back[2] == c, "Round-trip sides")
    return dict(n=n, core=m, scale=scale, status="certificate", counts=[count1, count2],
                assignments=4**len(small_primes(m)), coefficients=coeff, roots=roots,
                sides=[str(t) for t in back])


def summary(data):
    unique = set()
    all_cores = set()
    branches = [0,0]
    cases = 0
    swaps = 0
    largest = (0, 0)
    digest = sha256()
    for n in range(1, LIMIT+1):
        x = example(n, data)
        if x["status"] != "certificate":
            continue
        cases += 1
        all_cores.add(x["core"])
        if x["scale"] == 1:
            unique.add(n)
            branches[int(x["counts"][0] != 0)] += 1
        swaps += Fraction(x["sides"][0]) != Fraction(data.entries[n][5])
        largest = max(largest, (max(x["roots"]), n))
        row = [n, x["core"], *x["coefficients"], *x["roots"]]
        digest.update(("\t".join(map(str,row))+"\n").encode())
    require((cases, len(unique), branches) == (5742, 3503, [3050, 453]), "Unexpected coverage")
    require(all_cores == unique, "Core coverage")
    return "\n".join([
        "Integer descent round trip, Python integers and fractions. No Lean invocation.",
        "Uncompressed counts SHA256 " + COUNT_SHA,
        "Uncompressed witnesses SHA256 " + AREA_SHA,
        "PASS all 10000 rows, 5742 triangles, 3503 squarefree positives, 4258 count mismatches.",
        "PASS 3050 automatic and 453 positive balanced cases among the 3503 squarefree positives.",
        "PASS pairwise coprime parameters, four coefficient products, both quadratic equations, exact returned sides.",
        f"Leg swaps in normalization {swaps}. Largest natural root has {len(str(largest[0]))} digits, example n={largest[1]}.",
        "Rows n, core, four coefficients and four roots, tab-separated decimal SHA256 " + digest.hexdigest(),
        "The input table supplies every starting triangle. No global existence claim follows from this check.",
    ]) + "\n"


def verify():
    text = summary(load_catalog())
    require(REPORT.read_bytes() == text.encode(), "Different descent records")
    return text


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n", type=int, nargs="*")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--record", action="store_true")
    args = ap.parse_args()
    data = load_catalog()
    if args.record:
        REPORT.write_bytes(summary(data).encode())
    if not args.n:
        print(verify(),end="")
        return
    try:
        rows = [example(n, data) for n in args.n]
    except ValueError as e:
        ap.error(str(e))
    if args.json:
        print(json.dumps(rows, ensure_ascii=False))
        return
    for x in rows:
        n, m = x["n"], x["core"]
        k, j = x["counts"]
        if x["status"] != "certificate":
            print(f"{n}  约去平方因子后为 {m}，计数不符，2 × {k} ≠ {j}。")
            continue
        a,b,c,d = x["coefficients"]
        r,s,t,u = x["roots"]
        print(f"{n}  约去平方因子后为 {m}，2 × {k} = {j}，系数分配共有 {x['assignments']} 种。")
        print(f"  {m} = {a} × {b} × {c} × {d}")
        print(f"  {b} × {s}² − {a} × {r}² = {c} × {t}²")
        print(f"  {b} × {s}² + {a} × {r}² = {d} × {u}²")
        print("  按原面积还原的三边为 " + "，".join(x["sides"]) + "。")


if __name__ == "__main__":
    main()

"""离线查询有理直角三角形。仅在精确核对三边后确认面积。"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path
import re
from typing import NamedTuple
import zlib

ROOT = Path(__file__).resolve().parent.parent
V = ROOT / "verification"
LIMIT = 10000
MAX_DIGITS = 1024
COUNT_SHA = "5053a21e98d74e4840006971d827cb1b62fb3f99640145c1159cc9c6cc392a3d"
AREA_SHA = "595aa9c45e9ed86ec9b6406df27de9aabb750047c7169fd09e3e37b6686ccdc0"


class Counts(NamedTuple):
    scale: int
    core: int
    t1: int
    first: int
    t2: int
    second: int


class Catalog(NamedTuple):
    counts: list[Counts]
    cores: list[int]
    entries: dict[int, list[str]]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(value: str) -> int:
    if not re.fullmatch(rf"[+-]?[0-9]{{1,{MAX_DIGITS}}}", value):
        raise ValueError(f"请输入十进制整数，每个数最多 {MAX_DIGITS} 位。")
    return int(value)


def checked_lines(raw: bytes, expected: str, header: str):
    require(sha256(raw).hexdigest() == expected, "数据表校验失败，请使用与脚本配套的原表。")
    lines = raw.decode("ascii").splitlines()
    require(lines and lines[0] == header, "数据表列名不符。")
    return lines[1:]


def load_catalog() -> Catalog:
    """Read only two local tables. Compare the uncompressed data fingerprints."""
    lines = checked_lines((V/"counts-10000.tsv").read_bytes(), COUNT_SHA,
                          "n\tscale\tsquarefree_part\tt1\tT1\tt2\tT2\tpositive_and_equal")
    counts = []
    yes = []
    cores = []
    for n, line in enumerate(lines):
        parts = line.split("\t")
        require(len(parts) == 8 and parts[0] == str(n), "计数行错位。")
        c = Counts(*map(int, parts[1:7]))
        require(c.scale > 0 and c.scale**2*c.core == n, f"平方分解错误，n={n}。")
        if n > 0 and c.scale == 1:
            cores.append(n)
        hit = n > 0 and 2*c.first == c.second
        require(parts[7] == str(hit).lower(), f"计数标志错误，n={n}。")
        if hit:
            yes.append(n)
        counts.append(c)
    require(len(counts) == LIMIT+1 and len(cores) == 6083, "计数范围不全。")
    raw = gzip.decompress((V/"complete-areas.tsv.gz").read_bytes())
    lines = checked_lines(raw, AREA_SHA, "n\tm\tu\tv\tz\ta\tb\tc\torigin")
    entries = {}
    for n,line in zip(yes,lines,strict=True):
        row = line.split("\t")
        require(len(row) == 9 and row[0] == str(n), f"三角形行错位，n={n}。")
        entries[n] = row
    return Catalog(counts,cores,entries)


def reduce_area(n, catalog):
    if n <= LIMIT:
        c = catalog.counts[n]
        return c.scale, c.core
    # The squarefree part is unique. If it is covered, exactly one m
    # works. This uses at most 6083 small-divisor tests even on huge n.
    for m in catalog.cores:
        q,r = divmod(n,m)
        if not r:
            s = isqrt(q)
            if s*s == q:
                return s,m
    return None


def triangle(n, scale, m, entries):
    row = entries.get(m)
    require(row is not None and len(row) == 9 and row[:2] == [str(m),str(m)],
            f"核心证书缺失或错位，m={m}。")
    u,v,z0 = map(int,row[2:5])
    origin = row[8]
    require(origin in ("bounded","sieve","LMFDB"), f"证书来源错误，m={m}。")
    z = scale*z0
    require(0 < u < v and gcd(u,v) == 1 and z > 0 and z*z == n*u*v*(v*v-u*u),
            f"整数证书不成立，m={m}。")
    sides = tuple(Fraction(x)*scale for x in row[5:8])
    a,b,c = sides
    r = Fraction(n,z)
    require(sides == ((v*v-u*u)*r, 2*u*v*r, (v*v+u*u)*r), f"参数与三边不符，m={m}。")
    require(min(sides) > 0 and a*a+b*b == c*c and a*b == 2*n,
            f"边长或面积核验失败，m={m}。")
    if n <= LIMIT:
        expected = list(map(str,(n,m,u,v,z,a,b,c,origin)))
        require(entries.get(n) == expected, f"放大结果与原表不一致，n={n}。")
    return {
        "origin": origin,
        "certificate": {"u": str(u), "v": str(v), "z": str(z)},
        "sides": dict(zip("abc",map(str,sides))),
    }


def lookup(n: int, catalog: Catalog | None = None) -> dict:
    """Return exact decimal strings for large integers, and p/q for fractions.

    A count mismatch reports arithmetic only. An uncovered core does not
    imply anything about the existence of a triangle.
    """
    require(type(n) is int and abs(n) < 10**MAX_DIGITS,
            f"只接受至多 {MAX_DIGITS} 位的十进制整数。")
    result = {"n": str(n)}
    if n <= 0:
        return {**result, "status": "zero" if n == 0 else "negative"}
    if catalog is None:
        catalog = load_catalog()
    pair = reduce_area(n,catalog)
    if pair is None:
        return {**result, "status": "outside_table"}
    scale,m = pair
    c = catalog.counts[m]
    require(c.scale == 1 and c.core == m and scale*scale*m == n, "平方分解与核心表不符。")
    result.update(core=m,scale=str(scale),
                  counts={"t1":c.t1,"T1":c.first,"t2":c.t2,"T2":c.second})
    if 2*c.first != c.second:
        return {**result, "status": "count_mismatch"}
    return {**result, "status": "triangle", **triangle(n,scale,m,catalog.entries)}


def concise(s, full):
    if full or len(s) <= 48:
        return s
    return f"{s[:10]}…{s[-8:]}（共 {len(s.lstrip('-'))} 位）"


def describe(result, full=False):
    label = f"n={concise(result['n'],full)}"
    status = result["status"]
    if status == "zero":
        return label + "。零面积不在正面积查询范围内。"
    if status == "negative":
        return label + "。正边长三角形的面积必须大于零。"
    if status == "outside_table":
        return label + "。去掉平方因子后的核心超过 10,000，表中未覆盖，无法判断。"
    label += f"，平方分解 n=s^2×m，m={result['core']}，s={concise(result['scale'],full)}。"
    if status == "count_mismatch":
        c = result["counts"]
        return (label + f"约分后的倍数关系不成立，2×T({c['t1']})={2*c['T1']}，T({c['t2']})={c['T2']}。"
                "仅报告计数，未据此断定三角形不存在。")
    parts = []
    omitted = False
    for name, value in result["sides"].items():
        if full or len(value) <= 64:
            parts.append(f"{name}={value}")
        else:
            num,sep,den = value.partition("/")
            sizes = f"分子 {len(num)} 位、分母 {len(den)} 位" if sep else f"{len(num)} 位整数"
            parts.append(f"{name}（{sizes}）")
            omitted = True
    suffix = "长数已省略，用 --full 查看完整边长。" if omitted else ""
    return label + "已核验三边 " + "，".join(parts) + "。" + suffix


def self_test() -> str:
    """Check the entire lookup domain, large multiples, failure modes and output."""
    catalog = load_catalog()
    counts = Counter()
    squarefree = [True]*(LIMIT+1)
    for d in range(2,isqrt(LIMIT)+1):
        for j in range(d*d,LIMIT+1,d*d):
            squarefree[j] = False
    require(catalog.cores == [m for m in range(1,LIMIT+1) if squarefree[m]], "Squarefree list")

    def check(n, expected):
        result = lookup(n,catalog)
        status = result["status"]
        require(status == expected and result["n"] == str(n), f"Wrong status for {n}")
        if status != "triangle":
            require("sides" not in result and "certificate" not in result, "Unexpected output sides")
            return result
        a,b,c = (Fraction(result["sides"][key]) for key in "abc")
        # Cross-multiply the JSON fractions without the parameter formulas.
        p,q,r = a.numerator,b.numerator,c.numerator
        d,e,f = a.denominator,b.denominator,c.denominator
        require(min(p,q,r) > 0 and p*q == 2*n*d*e, "Exact area")
        require((p*e*f)**2+(q*d*f)**2 == (r*d*e)**2, "Exact Pythagoras")
        return result

    for n in range(1,LIMIT+1):
        c = catalog.counts[n]
        result = check(n,"triangle" if 2*c.first == c.second else "count_mismatch")
        require((int(result["scale"]),result["core"]) == (c.scale,c.core), "Core or scale")
        require(list(result["counts"].values()) == list(c[2:]), "Count values")
        counts[result["status"]] += 1
    require(counts == {"triangle":5742,"count_mismatch":4258}, "Coverage")
    scaled = check(24,"triangle")
    require((scaled["core"],scaled["scale"])==(6,"2") and
            tuple(scaled["counts"].values())==(64,0,16,0), "Reduce 24 before counting")
    # A direct check on the unreduced area gives the opposite answer.
    def raw_24(t):
        return sum(8*x*x+2*y*y+t*z*z==24
                   for x in range(-1,2) for y in range(-3,4) for z in range(-1,2))
    require((raw_24(64),raw_24(16))==(0,8) and 6*8==2*24 and 6**2+8**2==10**2,
            "Unreduced counterexample")
    examples = [
        check(0,"zero"), check(-6,"negative"), check(1,"count_mismatch"),
        check(9999,"triangle"), check(10000,"count_mismatch"),
        check(10001,"outside_table"), check(40004,"outside_table"),
        check(10001*(10**508+19)**2,"outside_table"),
    ]
    for m,s in [(5,10**200+3),(6,10**400+19),(157,10**509+1),(9533,10**509+7),
                (1,10**511),(10,10**511)]:
        result = check(m*s*s, "count_mismatch" if m in (1,10) else "triangle")
        require((result["core"],result["scale"]) == (m,str(s)), "Large square multiple")
        examples.append(result)
    require(json.loads(json.dumps(examples)) == examples, "JSON precision")
    require(all(len(describe(r)) < 330 for r in examples), "Summary bound")
    large = check(9533,"triangle")
    require("--full" in describe(large) and
            all(x in describe(large,True) for x in large["sides"].values()), "Full output")

    def rejected(action):
        try:
            action()
        except ValueError:
            return
        raise ValueError("Invalid input or damaged data was accepted")

    require(integer("+"+"9"*MAX_DIGITS) == 10**MAX_DIGITS-1, "Input limit")
    for bad in ("", "1.5", "5/2", "2e3", "3 4", "9"*(MAX_DIGITS+1)):
        rejected(lambda: integer(bad))
    rejected(lambda: lookup(10**MAX_DIGITS,catalog))
    rejected(lambda: checked_lines(b"damaged\n",COUNT_SHA,"header"))
    damaged = catalog.entries.copy()
    obj = catalog._replace(entries=damaged)
    for n,field,value in ((5,1,"1"),(5,2,"0"),(5,4,"31"),(5,5,"-3/2"),
                          (5,7,"7"),(5,8,"unknown"),(20,5,"999")):
        damaged[n] = catalog.entries[n].copy()
        damaged[n][field] = value
        rejected(lambda: lookup(n,obj))
        damaged[n] = catalog.entries[n]
    del damaged[5]
    rejected(lambda: lookup(5,obj))
    return "\n".join([
        "PASS all 10000 positive inputs through 10000, including 5742 exact triangles and 4258 count mismatches.",
        "PASS 6083 squarefree indices, exact rational sides, area, Pythagoras and square scaling.",
        "PASS n=24, raw counts (0,8), reduced core 6 with (0,0), triangle (6,8,10).",
        "PASS zero, negative, boundaries, uncovered cores and six large square multiples up to 1024 input digits.",
        "PASS exact JSON round trip, concise and full output, invalid inputs, digest check, seven damaged rows and one missing row.",
        "Count mismatches are reported as arithmetic facts only. Uncovered inputs carry no conclusion.",
        "Count table SHA256 " + COUNT_SHA,
        "Uncompressed triangle table SHA256 " + AREA_SHA,
        "Lookup source SHA256 " + sha256(Path(__file__).read_bytes()).hexdigest(),
        "",
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("areas", nargs="*", metavar="N", help="一个或多个十进制整数，每个最多 1024 位")
    parser.add_argument("--json", action="store_true", help="输出包含精确数值的 JSON 数组")
    parser.add_argument("--full", action="store_true", help="中文输出保留完整边长和输入数字")
    parser.add_argument("--self-test", action="store_true", help="核对全部行、边界、超长整数及损坏数据")
    parser.add_argument("--report", type=Path, help="把自测记录写入指定文件")
    args = parser.parse_intermixed_args()
    if args.self_test:
        if args.areas or args.json or args.full:
            parser.error("自测模式不接受查询参数。")
        report = self_test()
        if args.report:
            args.report.write_bytes(report.encode("utf8"))
        print(report,end="")
        return
    if not args.areas or args.report:
        parser.error("请提供一个或多个整数。--report 仅用于 --self-test。")
    try:
        numbers = [integer(s) for s in args.areas]
        catalog = load_catalog()
        results = [lookup(n,catalog) for n in numbers]
    except (ValueError, OSError, EOFError, ZeroDivisionError, zlib.error) as exc:
        parser.error(str(exc))
    if args.json:
        print(json.dumps(results, ensure_ascii=False, separators=(",",":")))
    else:
        for result in results:
            print(describe(result,args.full))


if __name__ == "__main__":
    main()

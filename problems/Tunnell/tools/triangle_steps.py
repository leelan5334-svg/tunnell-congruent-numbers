"""用精确分数反复构造同面积、斜边各不相同的正有理直角三角形。"""
from __future__ import annotations

import argparse
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import re
import zlib

import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"bounded/tools"))
import area_lookup


Triangle = tuple[Fraction, Fraction, Fraction]
MAX_STEPS = 6
MAX_INPUT = 512
MAX_BITS = 24_576
MAX_OUTPUT = 65_536


def require(test: bool, message: str) -> None:
    if not test:
        raise ValueError(message)


def parse_side(s: str) -> Fraction:
    """Accept integers, simple fractions and finite decimals, never floats."""
    require(len(s) <= MAX_INPUT and
            re.fullmatch(r"\+?(?:[0-9]+(?:/[0-9]+|\.[0-9]*)?|\.[0-9]+)", s) is not None,
            f"每条边须为正整数、分数或有限小数，最多 {MAX_INPUT} 个字符，不接受科学计数法。")
    try:
        q = Fraction(s)
    except ZeroDivisionError:
        raise ValueError("边长的分母不能为零。") from None
    require(q > 0, "三条边都必须大于零。")
    return q


def from_area(n: int, catalog: area_lookup.Catalog | None = None) -> Triangle:
    """Use a checked catalogue witness and confirm its requested area."""
    require(n > 0, "面积必须是正整数。已知三条边时可用 --sides 输入。")
    result = area_lookup.lookup(n, catalog)
    if result["status"] == "outside_table":
        raise ValueError("平方自由核超过 10,000，表中没有可用证书。可以改用 --sides。")
    require(result["status"] == "triangle", "约去平方因子后不满足 2×T₁=T₂，表中没有可用三角形。")
    a, b, c = (Fraction(result["sides"][key]) for key in "abc")
    require(a*b == 2*n, "初始三角形面积与查询值不符。")
    return a, b, c


def v2(q: Fraction) -> int:
    """Exponent of 2 in a nonzero rational, allowing negative values."""
    require(q != 0, "零没有有限的二进赋值。")
    u, v = abs(q.numerator), q.denominator
    return (u & -u).bit_length() - (v & -v).bit_length()


def _verify(sides: Triangle, i: int, area: Fraction | None = None,
            previous_v2: int | None = None) -> None:
    require(all(isinstance(x, Fraction) and x > 0 for x in sides),
            "三边必须是正有理数。")
    require(all(max(x.numerator.bit_length(), x.denominator.bit_length()) <= MAX_BITS
                for x in sides),
            f"第 {i} 步有分子或分母超过 {MAX_BITS} 比特，请减少步数或换用较短的初始边长。")
    a, b, c = sides
    require(a*a + b*b == c*c, f"第 {i} 步不满足勾股关系。请按两条直角边、斜边的顺序输入。")
    if area is not None:
        require(a*b == 2*area, f"第 {i} 步面积改变。")
    if previous_v2 is not None:
        require(v2(c) == previous_v2 - 1, f"第 {i} 步斜边的二进赋值没有恰好减一。")


def triangles(seed: Triangle, steps: int) -> list[Triangle]:
    """Return the checked seed and exactly `steps` further checked triples."""
    require(type(steps) is int and 1 <= steps <= MAX_STEPS,
            f"步数必须是 1 到 {MAX_STEPS} 之间的整数。")
    _verify(seed, 0)
    area = seed[0]*seed[1]/2
    result = [seed]
    for i in range(1, steps+1):
        a, b, c = result[-1]
        d = abs(a*a - b*b)
        require(d != 0, "两条直角边相等，无法使用此构造。")
        nxt = d/(2*c), 2*a*b*c/d, (c**4 + 4*a*a*b*b)/(2*c*d)
        _verify(nxt, i, area, v2(c))
        result.append(nxt)
    return result


def _decimal(n: int) -> str:
    # Each positive component has already passed the bit cap. Convert in
    # bounded blocks so even the largest table witness needs no global change
    # to Python's integer-to-string setting.
    chunks = []
    base = 10**500
    while n >= base:
        n, r = divmod(n, base)
        chunks.append(f"{r:0500d}")
    return str(n) + "".join(reversed(chunks))


def describe(seed: Triangle, steps: int, full: bool = False) -> str:
    series = triangles(seed, steps)
    lines = []
    shortened = False

    def show(q: Fraction) -> str:
        nonlocal shortened
        num = _decimal(q.numerator)
        den = _decimal(q.denominator)
        text = num if den == "1" else num + "/" + den
        if full or len(text) <= 160:
            return text
        shortened = True
        if den == "1":
            return f"（{len(num)} 位整数）"
        return f"（分子 {len(num)} 位、分母 {len(den)} 位）"

    a, b, _ = series[0]
    lines.append(f"共同面积为 {show(a*b/2)}。第 0 步为初始三角形。")
    for i, (a, b, c) in enumerate(series):
        lines.append(f"第 {i} 步  a={show(a)}，b={show(b)}，c={show(c)}，v₂(c)={v2(c)}")
    lines.append("逐步核验通过。三边为正，勾股关系和面积成立，斜边的二进赋值每步减一。")
    if shortened:
        lines.append("较长的分数已省略，使用 --full 查看完整数值。")
    output = "\n".join(lines)
    require(len(output) <= MAX_OUTPUT,
            f"完整输出超过 {MAX_OUTPUT} 个字符，请减少步数或去掉 --full。")
    return output


def audit() -> str:
    """Exercise every certified area, checking the output again with integers."""
    catalog = area_lookup.load_catalog()
    require(len(catalog.entries) == 5742, "证书表的面积总数不符。")
    biggest = 0
    for n in sorted(catalog.entries):
        seed, nxt = triangles(from_area(n, catalog), 1)
        a, b, c = nxt
        p, q, r = a.numerator, b.numerator, c.numerator
        x, y, z = a.denominator, b.denominator, c.denominator
        require(min(p, q, r) > 0 and p*q == 2*n*x*y, f"面积 {n} 的整数交叉相乘核验失败。")
        require((p*y*z)**2 + (q*x*z)**2 == (r*x*y)**2, f"面积 {n} 的勾股核验失败。")
        ratio = 2*c/seed[2]
        require(ratio.numerator % 2 == ratio.denominator % 2 == 1,
                f"面积 {n} 的斜边比值核验失败。")
        biggest = max(biggest, p.bit_length(), q.bit_length(), r.bit_length(),
                      x.bit_length(), y.bit_length(), z.bit_length())

    chain = triangles(from_area(6, catalog), 3)
    require(chain[1] == (Fraction(7, 10), Fraction(120, 7), Fraction(1201, 70)),
            "面积 6 的第一步与已知值不符。")
    require([v2(t[2]) for t in chain] == [0, -1, -2, -3], "连续迭代核验失败。")
    for k in (Fraction(1, 2), Fraction(1, 7), Fraction(3, 4)):
        scaled = triangles((4*k, 3*k, 5*k), 3)
        require(scaled[1:] == [tuple(k*x for x in t) for t in chain[1:]],
                "非整数面积的缩放或交换直角边核验失败。")
    require(parse_side("1.5") == parse_side("3/2") == Fraction(3, 2), "小数解析错误。")
    return "\n".join([
        "PASS 5742 certified integer areas, one exact step each, independently checked by cross multiplication.",
        "PASS positivity, Pythagoras, unchanged area and odd numerator and denominator of 2*c_next/c.",
        f"Maximum numerator or denominator after one step {biggest} bits.",
        "PASS area 6 and three nonintegral areas (3/2, 6/49, 27/8), three steps each, swapped legs and exact decimals.",
        "Triangle step source SHA256 " + sha256(Path(__file__).read_bytes()).hexdigest(),
        "",
    ])


def main() -> None:
    parser = argparse.ArgumentParser(
        description=__doc__, allow_abbrev=False,
        epilog="例如 python tools/triangle_steps.py 6 --steps 3 或 python tools/triangle_steps.py --sides 1.5 2 5/2 --steps 3")
    parser.add_argument("area", nargs="?", metavar="N", help="从离线表中查找正整数面积 N 的初始三角形")
    parser.add_argument("--sides", nargs=3, metavar=("A", "B", "C"),
                        help="直接输入两条直角边和斜边，支持正整数、分数和有限小数")
    parser.add_argument("--steps", metavar="K", help=f"在初始三角形之外再构造 K 组，默认 1，最多 {MAX_STEPS} 步")
    parser.add_argument("--full", action="store_true", help="完整显示长分数，超出输出上限时拒绝打印")
    parser.add_argument("--self-test", action="store_true", help="核验全部 5,742 个已知面积及非整数示例")
    args = parser.parse_args()
    try:
        if args.self_test:
            require(args.area is None and args.sides is None and args.steps is None and not args.full,
                    "--self-test 请单独使用。")
            print(audit(), end="")
            return
        require((args.area is None) != (args.sides is None), "请在正整数面积和 --sides A B C 中任选一种。")
        raw_steps = "1" if args.steps is None else args.steps
        require(re.fullmatch(r"[0-9]{1,2}", raw_steps) is not None and 1 <= int(raw_steps) <= MAX_STEPS,
                f"步数必须是 1 到 {MAX_STEPS} 之间的整数。")
        if args.sides is not None:
            a, b, c = map(parse_side, args.sides)
            seed = a, b, c
        else:
            require(len(args.area) <= MAX_INPUT, f"输入面积最多 {MAX_INPUT} 个字符。")
            seed = from_area(area_lookup.integer(args.area))
        print(describe(seed, int(raw_steps), args.full))
    except (ValueError, OSError, EOFError, ZeroDivisionError, zlib.error) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()

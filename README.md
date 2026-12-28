# Tunnell 判据与有理直角三角形

**Congruent numbers, finite witnesses and a Lean reduction to a published rank theorem** · 2026-12-28 复核版

对正的无平方因子整数 $n$，下表两行的 $T(t)$ 分别计数对应方程的有序整数解，正负号分别计数。

| 输入 | 方程 | 判据 |
|---|---|---|
| 奇数 | $n=2x^2+y^2+tz^2$ | $2T(32)=T(8)$ |
| 偶数 | $n=8x^2+2y^2+tz^2$ | $2T(64)=T(16)$ |

两道逆命题分别说明，满足等式时 $n$ 能成为正有理边长直角三角形的面积。本仓库在一个项目中共同维护奇、偶两支。对一般正整数先约去平方因子，再应用判据。

| 要看什么 | 对应材料 | 核验边界 |
|---|---|---|
| 一般逆命题 | [共同入口](problems/Tunnell/standalone/TunnellBoth.lean) · [原题比对](problems/Tunnell/audit/ElaboratedTargets.lean) | Lean 4.34.1，使用外部秩下界 |
| 一万以内的充分性 | [独立证明与数据](problems/Tunnell/bounded/README.md) · [构造解释](problems/Tunnell/notes/FINITE_PROOF.md) | 只需 Mathlib 和本地证书 |
| 恰有 5742 个同余数 | [有界双向结论](problems/Tunnell/standalone/BoundedIff.lean) | 排除遗漏还使用秩上界给出的必要性 |
| 解析与整数结构 | [消失阶](problems/Tunnell/notes/PARITY.md) · [中心值](problems/Tunnell/notes/VALUE_LEVELS.md) · [两条二次方程](problems/Tunnell/notes/DESCENT.md) | 区分解析结论与含秩假设的推论 |
| 正例与反例 | [无穷面积族](problems/Tunnell/notes/AREA_FAMILIES.md) · [三类计数障碍](problems/Tunnell/notes/PRIME_OBSTRUCTIONS.md) | 通用构造和百万范围计数另行检查 |

## 核心依赖与贡献

一般逆命题显式使用 OpenAI math 在[固定提交中导出的 RADCOM.lower](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/RADCOM.lean)。本地工作包括计数到中心零点的推导、秩定理的应用、有理点到三角形的衔接、题面对照、有限证书和补充构造。秩定理属于上游成果。这里记录本地核验结果，未宣称任何外部平台已验收。

[中文成果](RESULTS.md) · [版本和复核范围](VERIFY.md) · [下一步的研究价值](RESEARCH.md) · [候选点来源](problems/Tunnell/notes/AREA_SOURCES.md)

## 快速试算

只需 Python 3.11 或更新版本，在仓库根目录执行。给出的三边由程序按分数精确核对。

~~~text
python -B -X utf8 tools/check_package.py
python -B -X utf8 problems/Tunnell/bounded/tools/area_lookup.py 6 24 34 157 60000
python -B -X utf8 problems/Tunnell/tools/triangle_steps.py 6 --steps 3
python -B -X utf8 tools/check_coefficients.py
~~~

研究、证明与代码有 AI 参与。保留 [OpenAI](problems/Tunnell/compatibility/LICENSE-OAI.txt)、[Mathlib](problems/Tunnell/compatibility/LICENSE-Mathlib.txt) 和 [Goldbach](problems/Tunnell/compatibility/LICENSE-Goldbach.txt) 相关许可。数据库只用来提供候选有理点，出处见 [LMFDB](https://www.lmfdb.org/EllipticCurve/Q/CongruentNumbers)。

## 使用许可与署名

原创代码和 Lean 证明采用 [Apache-2.0](LICENSE)，原创论文、图表与说明采用 [CC BY 4.0](legal/CC-BY-4.0.txt)。两者都允许商用、修改和再分发。第三方材料沿用原许可。

> [tunnell-congruent-numbers](https://github.com/leelan5334-svg/tunnell-congruent-numbers) · Tunnell 判据与有理直角三角形 · 未修改

改编时请将“未修改”换成“已修改”并简述改动。参见[署名示例与第三方来源](ATTRIBUTION.md)、[代码署名声明](NOTICE)和[引用信息](CITATION.cff)。

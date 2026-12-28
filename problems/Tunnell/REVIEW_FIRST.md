# Tunnell 逆命题　两道原题审阅页

**两题的完整证明都已通过本机 Lean 4.34.1 严格检查。** 适用于所有满足题设的正整数，没有数值上限。证明复用了公开的椭圆曲线秩下界。本页仅讨论本地数学验证。

## 建议先看这三份文件

1. [两道原题与证明入口](standalone/TunnellBoth.lean)共用一项推导。末尾的 `.1` 取出奇数结论，`.2` 取出偶数结论。
2. [严格编译记录](verification/both-goals-434.txt)列出了两道原题的全名、固定版本及退出码 0。两题的公理清单均只有 `propext`、`Classical.choice`、`Quot.sound`。
3. [原题比对记录](verification/elaborated-434.txt)确认，先只导入 Mathlib 编译原题，再单独编译实际证明，最后[直接将证明交给原题](audit/ElaboratedTargets.lean)，三个步骤都已通过。这排除了漏掉一支、改变量词、颠倒倍数或额外假设 BSD 等问题。

[仓库复现说明](../../VERIFY.md)列出固定版本、依赖来源和核验命令。

## 两道题要求什么

设正整数 \(n\) 不含大于 1 的完全平方因子。\(T(t)\) 数的是满足对应方程的**有序整数三元组**，正负号分别计数。

| 原题 | 计数方程 | 已知条件 | 可以手算的例子 |
|---|---|---|---|
| [奇数](templates/prepare_odd.json) | \(n=2x^2+y^2+t z^2\) | \(2T(32)=T(8)\) | \(n=65\)，两项计数为 16、32 |
| [偶数](templates/prepare_even.json) | \(n=8x^2+2y^2+t z^2\) | \(2T(64)=T(16)\) | \(n=34\)，两项计数为 4、8 |

两题都要求推出存在有理数 \(a,b,c\)，满足 \(a^2+b^2=c^2\) 和 \(ab/2=n\)。上面两个例子依次可取 \((65/6,12,97/6)\) 和 \((17/6,24,145/6)\)。三边乘以 6 后分别是整数勾股数组 \((65,72,97)\) 和 \((17,144,145)\)。

## 为什么最后的证明只有一行

| 步骤 | 数学内容 | 依据 |
|---|---|---|
| 一 | 由计数等式推出曲线 \(E_n\colon y^2=x^3-n^2x\) 的 L 函数在 1 处为零，故解析消失阶至少为 1。 | [本地计数与中心值证明](local434/Conjectures/MathEncyclopedia/TunnellConverseOdd/CountsCentral.lean) |
| 二 | 由解析消失阶至少为 1，得到 \(E_n(\mathbb Q)\) 的代数秩至少为 1。 | [公开的秩下界定理](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/RADCOM.lean)和[本地应用](local434/Conjectures/MathEncyclopedia/TunnellConverseOdd/ConverseReduction.lean) |
| 三 | 从正秩得到可用的有理点，再构造所需三角形。 | [有理点与三角形的构造](local434/Conjectures/MathEncyclopedia/TunnellConverseOdd/Bridge.lean) |

最值得审的是第二步。`both_goals_of_lower` 仍需要一个秩下界证明，[原题入口](standalone/TunnellBoth.lean)传入 `RADCOM.lower` 提供它。该结果来自 OpenAI math 的固定公开版本。[上游构建记录](verification/bsd-434.txt)覆盖 14,599 个实际依赖模块。这次工作的贡献是补齐同余数的计数推导，把已有秩定理应用到原题，并核对全过程。

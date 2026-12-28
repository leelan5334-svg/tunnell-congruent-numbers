# 中心零点的奇偶性和两个独立点

设 \(n\) 是无平方因子的自然数，\(E_n\) 是 \(y^2=x^3-n^2x\)，\(L_n\) 是该曲线欧拉乘积的整延拓。记 \(k\) 为 \(L_n\) 在 \(s=1\) 的消失阶。中心值非零时 \(k=0\)。

本项目在 [Lean 4.36.0](../verification/parity-436.txt) 和 [Lean 4.34.1](../verification/parity-434.txt) 中都证明了下面的解析结论。它们不需要假设 BSD。

| \(n\bmod 8\) | \(k\) 的奇偶性 | 原题计数等式 |
|---|---|---|
| 5、6、7 | 奇数 | 自动成立，两个表示数都是 0 |
| 1、2、3 | 偶数 | 成立当且仅当 \(k\ge 2\) |

无平方因子的正整数不可能模 8 余 0 或 4。两组覆盖全部输入。这里给出的下界不能把 \(k=4\) 等可能性排除。

## 符号从哪里来

1. [非零性和有限阶](../standalone/ParityFinite.lean)证明 \(L_n(x)\to1\) 当实数 \(x\to+\infty\)。因此整函数不恒等于零，在任意复数点的消失阶都有限。记号 \(\mathbb N_\infty\) 中的无穷大情形由此排除。
2. [Fricke 变换](../standalone/ParitySigns.lean)给出权 2 尖点形式 \(F\) 的变换公式。奇数 \(n\) 取 \(M=32n^2\)，偶数 \(n=2m\) 取 \(M=64m^2\)。规定 \(\varepsilon_n=-1\) 当 \(n\bmod8\) 属于 \(\{5,6,7\}\)，其余取 \(+1\)。那么
   \[
   F\!\left(-\frac1{M\tau}\right)=-\varepsilon_n M\tau^2 F(\tau).
   \]
   代入 \(\tau=it\) 时，\((it)^2=-t^2\) 抵消公式前面的负号。这一步容易把两组余数的符号写反。
3. [Mellin 反射](../standalone/ParityMellin.lean)用 \(t\mapsto1/(Mt)\) 换元。在 Mathlib 的完备化约定下，级别因子单独写作
   \[
      M^s\Lambda(s)=\varepsilon_n M\Lambda(2-s).
   \]
4. [中心附近的等式](../standalone/ParityAnalytic.lean)取 \(U(s)=2/\Gamma_{\mathbb C}(s)\)。在 1 附近，\(L(s)=\Lambda(s)U(s)\)。于是
   \[
      M^sU(2-s)L(s)=\varepsilon_n M U(s)L(2-s).
   \]
   \(U\) 在 1 连续且 \(U(1)\ne0\)。只需局部等式，所以不依赖两个版本对 \(s=0\) 的定义差异。
5. [首个非零项](../standalone/ParityOrder.lean)给出一个通用引理。若 \(f\) 在 1 处解析且消失阶 \(k\) 有限，\(A,B\) 在 1 处连续，且 \(A(s)f(s)=B(s)f(2-s)\) 在 1 的某个邻域内成立，则 \(A(1)=B(1)(-1)^k\)。写 \(f(s)=(s-1)^k g(s)\)，在去心邻域约去同一幂，再用 \(g(1)\ne0\) 和乘子的连续性取极限。代回上式得到 \((-1)^k=\varepsilon_n\)。

结合[计数与中心零点的等价](../local434/Conjectures/MathEncyclopedia/TunnellConverseOdd/CentralCriterion.lean)，[order_profile 和 counts_iff_order_two](../standalone/ParityConsequences.lean)给出表中的结论。此文件中涉及代数秩的三个定理仍把秩下界或秩等式列为显式前提。

## 怎样得到有理点

[短方程适配](../standalone/ShortModel.lean)取整系数 \(a=-n^2,b=0\)。非零判别条件直接由 \(n\ne0\) 得出。应用短方程命题时用恒等变换，点群通过加法等价转回 \(E_n(\mathbb Q)\)。若解析阶为 \(k>0\)，短方程下界提供 \(k\) 个整数线性无关的有理点。对 \(0<r\le k\) 限制到其中 \(r\) 个，保持线性无关。

- 取 \(r=1\) 足以推出两道原题。取 \(r=2\) 得到非自动分支上计数成立时有两个独立点。这个适配过程由本地解析论证提供有限阶，无须另传代数秩上界。
- [实际应用](../standalone/ShortConclusion.lean)使用上游 [Join.LowerShort](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/RADCOM/Join/Part24.lean) 消去短方程前提。[原题入口](../standalone/TunnellBoth.lean)直接使用同一上游工程导出的通用下界。两条应用路线共用外部数学成果。
- [秩的奇偶性](../standalone/RankParity.lean)直接使用秩等式。对模 8 余 1、2、3 的无平方因子数，代数秩至少为 2、计数等式成立、存在相应三角形三者等价。这里的存在证明没有输出那两个点的坐标。

[复核范围与运行方式](../../../VERIFY.md)

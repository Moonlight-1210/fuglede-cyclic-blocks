# 双向分叉、四点相位与精确零点检验

## 1. 适用于 \(p=2\) 的同时删位

设 \(N=p^a w>0\)，\(p\) 为素数，\(p\nmid w\)，\(\zeta_d=e^{2\pi i/d}\)。非空的两个等长列表 \(A_i,B_j\) 满足 \(0\le A_i<N\)，矩阵 \(U_{ij}=\zeta_N^{A_i B_j}\) 的不同行两两正交。记
\[
 B_j\equiv w y_j\pmod {p^a},\qquad B_j\equiv p^a b_j\pmod w,\qquad
 U_{ij}=\zeta_w^{A_i b_j}\zeta_{p^a}^{A_i y_j}.
\]
写 \([x]_k\) 为从零编号的第 \(k\) 个 \(p\) 进制数字。列表 \(A\) 在第 \(k\) 位分叉指有一对行，其在模 \(p^k\) 下相同，在模 \(p^{k+1}\) 下不同。令 \(S\) 收集全部如下位置 \(k<a\)，即 \(A\) 在第 \(k\) 位分叉，且 \(B\) 在第 \(\ell(k)=a-1-k\) 位分叉。乘以单位保持每层的等价关系，故可把 \(B\) 换成 \(y\)。

**定理**　任取含 \(S\) 的递增位表 \(K=(k_0,\ldots,k_{n-1})\)，其中各位都小于 \(a\)。对原行前缀的任意函数 \(f_k\)，令
\[
 V_i=\sum_{t<n}p^t\big(([A_i]_{k_t}+f_{k_t}(A_i\bmod p^{k_t}))\bmod p\big),
 \qquad
 Y_j=\sum_{t<n}p^{n-1-t}[y_j]_{\ell(k_t)}.
\]
则短矩阵 \(U'_{ij}=\zeta_w^{A_i b_j}\zeta_{p^n}^{V_i Y_j}\) 满足 \(U'(U')^*=mI\)，其中 \(m\) 是原列表长度。列标 \(Y_j\) 与各 \(f_k\) 的选择无关。这里 \(S\) 是一个充分的保留集，未声称它极小。

**证明**　把 \(U'_{ij}/U_{ij}\) 写成 \(\prod_{l<a}R_l(A_i,y_j)\)。每个 \(R_l\) 是同一对原始父前缀及原始子数字上的新旧掩模之比。父前缀长度为 \(l,\ell(l)\)。被删位置的新掩模恒为 \(1\)。保留位置若位表在它之后还有 \(q\) 项，以 \(v\) 表示这些项从该列父前缀抽出的反向数字所构成的整数，记 \(t=f_l(A_i\bmod p^l)\)。在父格内新掩模的两个子标为 \(u,j'\)，其值是
\[
 \zeta_{p^{q+1}}^{((u+t)\bmod p)(p^q j'+v)}
 =\zeta_{p^{q+1}}^{((u+t)\bmod p)v}\,
  \zeta_p^{t j'}\,\zeta_p^{u j'}.
\]
原掩模也有此形式，取完整位表和零位移。故在保留位的任意固定父格内，\(R_l\) 是一个行因子与一个列因子的乘积。所有比值的模都为 \(1\)。逐层因子恢复短矩阵见 [Digits.recovered](../Lean/FugledeDigitsSelection.lean) 与 [Binary.shorter_entry](../Lean/FugledeBinary.lean)。

针对两行 \(i,i'\)，若 \(A_i\equiv A_{i'}\pmod {p^a}\)，每个因子对两行完全相同，两行的内积保持。否则取其首次分叉位 \(k\)，并在模 \(p^{\ell(k)}\) 相同的任意两列 \(r,s\) 上比较四角。每层都有
\[
 R_l(A_i,y_r) R_l(A_{i'},y_s)
 =R_l(A_i,y_s) R_l(A_{i'},y_r).
\]
理由分三种情况。

* 当 \(l<k\)，两行共享该层的行父前缀与子数字。
* 当 \(l>k\)，两列共享该层的列父前缀与子数字。
* 当 \(l=k\)，四角位于同一父格。若 \(k\) 在位表内，使用上面的因子分离。若 \(k\) 被删除，由 \(S\subseteq K\) 可知对向列层没有分叉，两列仍共享子数字。

于是两行内积中每项的新旧比值在每个模 \(p^{\ell(k)}\) 的列余类上恒定。原矩阵中每个此类的部分内积为零。事实上以 \(D=p^{k+1}w\) 平移行差的频率指数任意整数倍，模 \(N\) 的指数与 \(N\) 的最大公因数不变，因为行差不被 \(p^{k+1}\) 整除。通过有理最小多项式可传递这些零点，再对列余类作有限 Fourier 反演即可。逐类乘以常数后仍相消，得到所需正交性。

相关 Lean 定理为 [Binary.separated 与 Binary.cross_factor](../Lean/FugledeBinaryMask.lean)、[Cyclic.opposite_sum](../Lean/FugledeCyclic.lean)、[Binary.reduction](../Lean/FugledeBinary.lean)。整个论证在二进制下也适用，因为只比较已知掩模的四角，不需要分类二阶父格的全部投影。

## 2. 转换到标准循环谱对

给定短矩阵，取 \(0\le U_i<p^n w\) 为
\[
 U_i\equiv V_i\pmod {p^n},\qquad U_i\equiv A_i\pmod w
\]
的中国剩余代表，令 \(D_j=p^n b_j+wY_j\)。则
\[
 \zeta_{p^nw}^{U_iD_j}=\zeta_w^{A_i b_j}\zeta_{p^n}^{V_iY_j}.
\]
这包括 \(n=0\) 与 \(w=1\) 的情形。见 [Binary.crt_rows](../Lean/FugledeBinaryCRT.lean)。

结合 [双侧宽度界](Width.md) 的二进制分支及奇素数行列式分支，[Binary.trial](../Lean/FugledeBinaryBound.lean) 给出 [Global.Trial](../Lean/FugledeFinite.lean)。对任意预先指定的权族 \(W\)，可选择一次位移，使短谱对满足相应纯阶配额与加权零点检验时，原列表同样满足。取所有横向混合检验为 \(W\)，可据此作模数递降。[Global.fixed_cardinality](../Lean/FugledeFixed.lean) 由此把固定基数的全模数 CM 命题归约为一个给定模数上的命题。此归约保留的是特定零点条件。仅知某个短谱对可以平铺，仍不能直接断言原谱对可以平铺。

## 3. 本原单位根乘积与阶的传递

对有限素数集 \(s\) 和非负函数 \(e\)，
\[
 z=\prod_{p\in s}\zeta_{p^{e(p)}}\quad\text{的阶为}\quad d=\prod_{p\in s}p^{e(p)}.
\]
这是相互交换、阶互素的元素相乘时阶相乘的逐项应用。对任意列表 \(A\)，若 \(\sum_i z^{A_i}=0\)，则 \(\sum_i (z')^{A_i}=0\) 对每个本原 \(d\) 次单位根 \(z'\) 均成立。取 \(P(X)=\sum_i X^{A_i}\in\mathbb Q[X]\)，两根有同一个有理最小多项式 \(\Phi_d\)，因此代入消失等价于同一多项式整除。

特别地，若 \(A\) 通过全局 CM 检验，\(0<t<N\)，且 \(d=\operatorname{ord}(\zeta_N^t)\) 的每个素数幂整部分 \(p^{v_p(d)}\) 都是 \(A\) 的纯阶零点，则 \(\sum_i(\zeta_N^t)^{A_i}=0\)。证明在混合条件中取 \(s\) 为 \(d\) 的素因子集，以 \(e(p)=v_p(d)\) 代入上式。见 [Global.primitive_product、Global.CM.vanish 与 Global.CM.frequency](../Lean/FugledeBinaryCharacter.lean)。

## 4. 只用整数的零点判定

对 \(n>0\)，置 \(\mathcal P=\{p:p\mid n,\ p\text{ 为素数}\}\)，并在 \(\mathbb Z[X]/(X^n-1)\) 中形成
\[
 Q(X)=\left(\prod_{p\in\mathcal P}(1-X^{n/p})\right)
      \sum_i X^{A_i}.
\]
对每个 \(0\le v<n\)，其系数可直接按整数计算为
\[
 c_v=\sum_{T\subseteq\mathcal P}(-1)^{|T|}
       \#\left\{i:A_i+\sum_{p\in T}n/p\equiv v\pmod n\right\}.
\]
若 \(z\) 为任意本原 \(n\) 次单位根，则
\[
 \sum_i z^{A_i}=0\quad\Longleftrightarrow\quad \forall\,0\le v<n,\ c_v=0.
\]

从左向右看，对 \((j,n)=1\) 的 \(j\) 使用第 3 节的最小多项式传递。对其余 \(j\)，取 \(p\mid(j,n)\)，则 \(1-(z^j)^{n/p}=0\)。故所有 \(Q(z^j)\) 都为零，而
\[
 n c_v=\sum_{j=0}^{n-1} Q(z^j) z^{-jv}.
\]
反向由 \(Q(z)=0\) 及每个 \(1-z^{n/p}\ne0\) 得证。若 \(n=1\)，空积等于 \(1\)，检验等于检查列表是否为空。

实现中只需检查可能出现的余数，因而在全区间和可能支持列表中取较短者，最多检查 \(\min(n,m\,2^{|\mathcal P|})\) 项，可有重复。这是检查的系数个数上界，未把单个系数的求值、素因数分解或完整谱对枚举算成常数时间。见 [Exact.check_support、Exact.inverse 与 Exact.check_iff](../Lean/FugledeBinaryDifference.lean)。

[三项布尔检验](../Lean/FugledeBinaryDecide.lean) 的正确性分别由同名带 `_iff` 后缀的定理给出。

| 函数 | 输入与测试阶 |
|---|---|
| `Exact.checkRows N A B` | 对每对不同行取 \(c=(A_i\bmod N)+N-(A_j\bmod N)>0\)，以 \(n=N/\gcd(N,c)\) 检验 \(B\) |
| `Exact.checkZero N A p k` | 检验 \(p\) 素、\(p^{k+1}\mid N\) 及 \(A\) 在 \(p^{k+1}\) 阶消失 |
| `Exact.checkMixed A s f` | 对有限素数集 \(s\)，以 \(n=\prod_{p\in s}p^{f(p)+1}\) 检验 \(A\) |

计算只用有限枚举和整数运算。复数、代数根与最小多项式只在正确性证明中出现。


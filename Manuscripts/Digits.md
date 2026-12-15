# 多层行列式、任意位置删位与共同补集回升

本说明对应 Lean 的 `Fuglede.Digits` 命名空间，沿用交接稿的谱对约定。这里数字从零开始编号。下文将局部数据的适用性、由数据导出的结论和仍待解决的问题分开。所有结论都允许零维父空间。文中没有作优先权判断。

## 1. 不要求跨层基一致的组装

设 \(G\) 为父格的有限标号集，\(k(g)\in[0,a)\) 为层号。设各父空间维数为 \(n_g\)，配有矩形矩阵 \(L_g,R_g\)，使 \(R_gL_g=I_{n_g}\) 且同一层的不同父格满足 \(R_gL_h=0\)。对任意方阵 \(V_g\)，令

\[
 D_g=L_g(V_g-I)R_g,\qquad M_k=I+\sum_{k(g)=k}D_g .
\]

同层不同的 \(D_gD_h\) 为零，故 \(M_k=\prod_{k(g)=k}(I+D_g)\)。由矩形行列式恒等式
\(\det(I+D_g)=\det(I+(V_g-I)R_gL_g)=\det V_g\)，得到

\[
 \det(M_{a-1}\cdots M_0U)=\det U\prod_g\det V_g.
\]

不同层的 \(R_gL_h\) 没有附加条件。因而每个局部 \(V_g\) 可采用自身的基和固定输入变换。若 \(V_g=W_g[Z_g]T_g\)，交接稿定理 1 的条件在该父格成立，则

\[
 \det(M_{a-1}\cdots M_0U)
   = c\prod_g(\det Z_g)^{d_g}
       \prod_{g,i,j}(Z_g)_{ij}^{r^g_{ij}}. \tag{A}
\]

其中 \(c\) 合并了 \(\det U,\det T_g\) 和所有局部常数。若某次代入得到可逆矩阵，则 \(c\ne0\)。该组装允许 \(T_g\) 取原变换的逆，因此能在同一环境空间中表示各个转移算子。

Lean 定理 `Tower.assembly` 由嵌套投影、相对交换、叶端条件、单层算子一致性和边乘数一致性推出逐项掩模等于有序矩阵乘积。`Tower.factorization` 调用 `Blocks.hadamard_determinant` 完成 (A)，同时返回所有局部维数与迹公式。`Tower.reduction` 再接入第 2、3、4 节结论。对实际的奇素数循环谱对，另一路 Lean 证明可在原环境空间中直接进行。`Blocks.cyclic_reduction` 逐项导出这些结构，输入只涉及谱对的原始行正交和群阶、代表范围与素数条件，见第 7 节。

## 2. 一元专门化同时提取所有父格的极端系数

取 \(p\ge2\)，设每个标量掩模为 \(p\times p\)。记一条矩阵元对应的路径为 \(\Gamma_{xy}\subset G\)，它在父格 \(g\) 使用的两个数字为 \(i_g,j_g\)。在这里将所有原 \(p\) 相位都计入标量掩模，故

\[
 B[Z]_{xy}=A_{xy}\prod_{g\in\Gamma_{xy}}(Z_g)_{i_gj_g},
 \qquad A_{xy}=\chi_{y_H}(x_H).
\]

这和交接稿的约定相差每个父格内的固定行相位。具体而言，在第 \(k\) 层，上述约定的原始掩模为
\(\rho_{a-k}^{i(p^{a-1-k}j+v)}\)，其中
\(\rho_s=e^{2\pi i/p^s}\)，\(v=y_p\bmod p^{a-1-k}\)。它是傅里叶矩阵 \((\rho_1^{ij})\) 乘以行相位 \(\rho_{a-k}^{iv}\)。将固定行相位吸收到自变量中仅改变 (A) 的常数。两种约定的所有指数都相同。

令每个 \(Z_g\) 的对角线恒为 \(1\)，非对角线统一为 \(t\)。则矩阵元是 \(A_{xy}t^{n_{xy}}\)，其中 \(n_{xy}\) 为路径上不等数字对 \(i_g\ne j_g\) 的个数。由 (A) 得

\[
 \det(A_{xy}t^{n_{xy}})
  = c\,q(t)^D t^S,\quad q(0)=1,\quad
 D=\sum_g d_g,\quad S=\sum_{g,i\ne j}r^g_{ij}.
\]

此处 \(q\) 为单个标量掩模的行列式。最低可能次 \(t^S\) 的系数恰为 \(c\)。只需 (A) 对复数代入逐点成立，一元多项式恒等原理即可恢复系数恒等。若 \(A_{xy}\) 均为代数整数，则 \(c\) 是代数整数。这样无需引入多元单项式次序。

在原始 Hadamard 掩模处取行列式平方模。记 \(m\) 为矩阵阶数，则

\[
  m^m=p^{pD}c\overline c,\qquad
  p^{pD}\mid m^m,\qquad pD\le m v_p(m) \quad (p\text{ 为素数}).
\]

中间结论使用有理代数整数为整数。Lean 中 `extremal_integral`、`Shape.valuation`、`total_bound` 覆盖这些步骤。若原始掩模随父格不同，先用下一节的等模替换改成同一个傅里叶矩阵再计算。

## 3. 删位的精确判据

对一个 \(m\times m\) 平坦矩阵 \(V\)，即所有元素模长为 \(1\)，有

\[
 V V^*=mI \quad\Longleftrightarrow\quad |\det V|^2=m^m.
\]

逆向证明中，\(V V^*\) 的特征值除以 \(m\) 后均为正数，和为 \(m\)，积为 \(1\)。逐项用 \(\log x\le x-1\) 且等号仅在 \(x=1\)，得到每个特征值为 \(m\)。Lean 中由谱定理证明了这个判据，并通过 `Shape.replace` 得到任意平坦替换只需保留各 \(d_g>0\) 处的行列式平方模。

现将任意多个父格改为任意奇异平坦掩模，其他父格改为任意 Hadamard 掩模。只要有被改为奇异的父格满足 \(d_g>0\)，(A) 的行列式即为零。反过来，当这些父格的 \(d_g\) 都为零，行列式平方模保持 \(m^m\)。所以对这批替换，

\[
 \text{矩阵可逆}\ \Longleftrightarrow\
 \text{矩阵仍满足谱正交}\ \Longleftrightarrow\
 \text{每个改为奇异掩模的父格都满足 }d_g=0. \tag{B}
\]

对真实数字压缩，取严格递增保留位表 \(K=(k_0,\ldots,k_{n-1})\)。记 \(i_k\) 为原第 \(k\) 个行数字，\(j_k\) 为原第 \(a-1-k\) 个列数字。对每个保留数字任取原低位前缀的函数 \(f_k\)，置

\[
 \tilde i_{k_s}=(i_{k_s}+f_{k_s}(x_p\bmod p^{k_s}))\bmod p,
 \quad X=\sum_{s=0}^{n-1}p^s\tilde i_{k_s},
 \quad Y=\sum_{s=0}^{n-1}p^{n-1-s}j_{k_s}.
\]

在 \(k_s\) 对应父格内置 \(b=n-1-s\) 和 \(w=\sum_{t>s}p^{n-1-t}j_{k_t}\)。因 \(k_t>k_s\)，\(w\) 完全由原列前缀决定。使用掩模

\[
 Z_g(i,j)=\rho_{b+1}^{((i+f_{k_s}(u))\bmod p)(p^b j+w)} .
\]

这是傅里叶矩阵的行置换并乘行相位。删去位置的掩模全为 \(1\)。上述全部掩模之积恰为 \(\rho_n^{XY}\)，证明可递推剥离最小保留位，用
\(\rho_{b+1}^p=\rho_b\) 消去整周期。因而 (B) 实际给出了**压缩字符矩阵**的充要条件。所有允许的 \(f_k\) 都给出同一列谱，且行列标号均保持单射。

Lean 中 `picked_product`、`recovered`、`full_character` 对原整数代表直接计算所有父格、子数字和短字符，`simultaneous` 证明 (B) 对任意保留位表和任意前缀平移成立，`common_spectrum` 和 `Spectral.injective` 将结果表达成模群中的谱列表和单射性。该证明没有在二进制情形断言 (A) 自动成立。

## 4. 以 \(p\)-进阶区分活跃父格

写 \(v=v_p(m)\)。任意父格选一对子格计数 \(s_g,t_g\)。局部迹公式和交叉秩给出

\[
  p\,s_gt_g=m(pr_g+d_g),\qquad
  m\mid s_gt_h\quad(k(g)<k(h)).
\]

若 \(p\nmid d_g\)，则 \(s_g,t_g>0\)，记 \(\alpha_g=v_p(s_g),\ \beta_g=v_p(t_g)\)。于是

\[
 \alpha_g+\beta_g=v-1.
\]

若 \(g,h\) 均满足此条件且 \(k(g)<k(h)\)，则
\(\alpha_g+\beta_h\ge v\)，故
\(\alpha_g>\alpha_h\) 且 \(\beta_g<\beta_h\)。
这证明**存在 \(p\nmid d_g\) 的层最多 \(v\) 个**，无须 \(m<p^2\)。其余活跃层每层至少有一个正的 \(p\) 倍数 \(d_g\)，每层至少消耗 \(p^2\) 的总估值配额。因此总活跃层数至多
\(v+\lfloor m v/p^2\rfloor\)，还可扣除第一类层已使用的配额。Lean 的 `visible_order`、`visible_count` 与 `invisible_cost` 分别核验有序性、第一类基数和第二类成本。

当 \(m<p^2\) 时，\(v\le1\)，第二类层不存在，活跃层至多一层。若 \(p\nmid m\) 则没有活跃层。`small_size` 和 `Tower.reduction` 进一步给出可保留的长度至多一的列表，对所有允许的前缀平移同时有效。

## 5. 共同补集如何回升

设 \(P:G\to G'\) 为任意映射，\(A=(a_i)\) 为带标号列表。对 \(C\subset G'\) 构造

\[
 C^\uparrow=\{z\in G:-P(-z)\in C\}.
\]

对每个目标 \(t\in G\)，有
\(t-a_i\in C^\uparrow\Longleftrightarrow -P(a_i-t)\in C\)。
故 \(A\oplus C^\uparrow=G\) 当且仅当每个列表 \(P(A-t)\) 与 \(C\) 在零点恰有一种表示。特别地，若全部这些列表有共同平铺补集 \(C\)，即充分。负号不能对一般映射随意移入 \(P\)。

令 \(P\) 为任意保留位的投影，横向因子保持不动。对原 \(p\) 坐标加上整数代表 \(b\)，第 \(k\) 位的变化为

\[
 i_k(x+b)\equiv i_k(x)+\big\lfloor((x\bmod p^k)+b)/p^k\big\rfloor \pmod p .
\]

这是第 3 节允许的前缀平移，横向整体平移也不影响补集。因此若固定压缩列谱的全部对应行集合有共同补集 \(C\)，则上述 \(C^\uparrow\) 可平铺原集合。实际只需前缀平移族有共同补集。`lift_iff`、`lift_digits` 和 `lift_chain` 核验了这三层命题。一个特定压缩行列表的平铺补集，并不由这些论证自动得到所需的共同性。

## 6. 纯零点与混合零点的回传

`FugledeDigitsCM.lean` 把上面的前缀平移与 `Fuglede.Switch` 的逐位二值选择接起来。对给定的横向权族 \(W\)，`RowsCM` 指至少 \(v_p(m)\) 个不同的纯 \(p\) 幂阶消失，以及每个纯消失处对所有 \(w\in W\) 均有混合消失。由整系数掩模的圆分因子计数，纯零点数实际恰为 \(v_p(m)\)。

`shape_CM` 的输入是原始平坦字符矩阵的谱正交、(A)、所删各 \(d_g=0\)、严格递增的保留位，以及缩短后在同一压缩列谱、同一横向行列表下的谱列表都满足上述条件的假设。输出为原列表的同一条件。证明将递归打包与有限和打包精确相等化，随后应用 `Switch.exact_zeros` 和 `Switch.reflect_all`。该项结论无需共同平铺补集。横向权族应按实际需求取值，不能从谱正交直接假定任意权的混合消失。

上述回升与反射均为有明确前提的归约。把较小群上的假设普遍证明、把普通平铺补集升级成共同补集、对一般谱对排除所有多余的活跃层，仍属独立问题。


## 7. 从原生循环群到上述全部步骤

令 \(N=p^a w>0\)，其中 \(p>2\) 为素数且 \(p\nmid w\)，\(\zeta_N=e^{2\pi i/N}\)。令 \(x_i,B_j\) 为同样长度的两个非空整数列表，\(0\le x_i<N\)，满足

\[
 \sum_j (\zeta_N^{x_i})^{B_j}/(\zeta_N^{x_t})^{B_j}=0
 \qquad(i\ne t).
\]

在 `cyclic_input` 中选择 \(y_j,b_j\) 使
\(B_j\equiv w y_j\bmod p^a\)，
\(B_j\equiv p^a b_j\bmod w\)。
两个同余式相加得
\(B_j\equiv w y_j+p^a b_j\bmod N\)。
所以未归一化的矩阵元是

\[
 U_{ij}=(\zeta_w)^{x_i b_j}\rho_a^{x_i y_j}.
\]

这固定了第 2 节所用的横向因子和原始掩模。`residue_split` 证明乘以 \(w\) 后的最后一位标记恰好枚举每个父格的 \(p\) 个子格。`Blocks.cyclic_parent` 给出每个父格的支撑投影、维数、迹与局部行列式，`ambient_chain` 与 `Blocks.join` 给出有序乘积的行列式。

实际矩阵乘积的逐项核对可表述如下。令 \(P_k(i)\) 为行 \(i\) 所在深度 \(k\) 余类投影，\(F_j\) 为保留原矩阵第 \(j\) 列、其他列清零所得的矩阵。\(M_k\) 为第 \(k\) 层的全部父空间转移。由相邻的交换切口，

\[
 P_{k+1}(i)M_kP_k(i)=P_{k+1}(i)M_k .
\]

而 \(P_{k+1}(i)M_k F_j\) 中只有由 \(x_i,y_j\) 指定的父格与子格有贡献，故它等于
\(\alpha_{ijk} P_{k+1}(i)F_j\)，其中 \(\alpha_{ijk}\) 是新掩模项与原掩模项的比。前一式使后一式可沿层数归纳。因此所有层的有序乘积左乘 \(U\) 时，第 \(ij\) 个元素变成 \(U_{ij}\prod_k\alpha_{ijk}\)。这正是 `column_rec`、`chain_to_mask`、`grid_chain` 证明的矩阵恒等式。

最终 `Blocks.cyclic_reduction` 由上述原始行和得到同一组 \(c,d,r\)，同时满足第 1 至 4 节的行列式、估值、计数和删位结论。此处每次论证只处理固定的一个奇素数及其任意多层数字。

## 8. 两个单次检验的量词次序

`FugledeDigitsEnd.lean` 将第 7 节接到 `Switch.one_witness` 与 `Cover.product_lift`。在 \(m<p^2\) 下，`short_trials` 由原始循环行正交给出一个长度 \(n\le1\) 的保留位表。在同一压缩列谱下有以下两个结论。

1. 对每个预先给定的横向权族 \(W\)，存在一个实际的压缩谱列表 \(V_W\)。若 \(V_W\) 通过第 6 节的纯零点和混合零点检验，则原列表也通过。这里的压缩允许依赖 \(W\)。
2. 对每个固定的横向因子 \(D\subset\mathbb Z_w\)，存在一个实际的压缩谱列表 \(V_D\)。对每个 \(C\subset\mathbb Z_{p^n}\)，若 \(V_D\) 与横向行标号一起可由 \(C\times D\) 平铺，则原列表可在 \(\mathbb Z_N\) 中平铺。`crt_tiles` 在最后用中国剩余同构把补集带回原循环群。

更一般地，`cm_trial` 和 `product_trial` 允许保留任意多位，只要每个被丢弃的父格满足 \(d_g=0\)。这两个见证可以不同。第二项中 \(V_D\) 的选择先于 \(C\)，晚于 \(D\)。若只知道每个压缩列表都有某个任意形状的补集，或只知道横向因子可依列表变化，就不能直接套用这个结论。这里没有断言一般一维猜想成立。


## 9. 整个奇数直因子的消去与同态回升

设 \(N=HK>0\)，\(H\) 是奇数，\((H,K)=(H,m)=1\)。对于标准循环谱对 \(A,B\)，`odd_project` 证明 \((A\bmod K,B\bmod K)\) 仍是标准谱对。这里最后的列标号是原始余数，已消去坐标变换时引入的单位倍数。

证明先取 \(p^a\Vert H\)，置 \(w=N/p^a\)。第 7 节给出 \(b\) 满足 \(p^a b_j\equiv B_j\bmod w\)。由于 \(p\nmid m\)，`Reduction.delete_all` 给出横向矩阵正交。若一对行的差用正代表 \(c\) 表示，则原消失和以 \(\zeta_w^c\) 为变量。由 \((p^a,w)=1\)，\(\zeta_w^c\) 与 \(\zeta_w^{p^a c}\) 的阶相同，两者具有同一个有理最小多项式。`rows_scale` 用这个等式消去列的单位缩放，`odd_prime_power_project` 给出单个素数幂的投影，随后对剩余奇因子强归纳。

对任意 \(K\mid N\)，令 \(\pi:\mathbb Z_N\to\mathbb Z_K\) 为商映射。每个 \(C\subset\mathbb Z_K\) 都满足

\[
 A\oplus\pi^{-1}(C)=\mathbb Z_N
  \quad\Longleftrightarrow\quad
 (\pi A)\oplus C=\mathbb Z_K,
\]

这里两边都按标号要求表示唯一。这由 \(\pi(t-A_i)=\pi(t)-\pi(A_i)\) 和满射性得到。`quotient_iff` 与 `odd_common` 证明了该等价及其对同谱族共同补集的统一回升。此项可用作既有奇素数消去机制的形式化接口，不能把该同态论证套用到内部数字的压缩。


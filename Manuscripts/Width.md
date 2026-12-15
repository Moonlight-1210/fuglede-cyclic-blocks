# 两侧前缀的宽度和压缩深度

## 一、整数矩形

设 \(p\) 为素数，\(p^a\mid N\)，\(N>0\)。令 \(A_i,B_j\) 为等长的非空自然数列表，长度 \(m\)，\(A_i<N\)。假定矩阵 \((\zeta_N^{A_iB_j})_{ij}\) 的不同行两两正交，其中 \(\zeta_N\) 是任一本原 \(N\) 次单位根。记
\[
 u_h=\#\{A_i\bmod p^h\},\qquad v_\ell=\#\{B_j\bmod p^\ell\},\qquad
 d=\max\{t:t\mid m,\ t^2\le m\}.
\]
两个宽度从 \(1\) 开始，随深度单调不减。只要 \(h+\ell\le a\)，即有
\[
 \exists r,s\in\mathbb N,\qquad m=rs,\qquad u_h\le r,\quad v_\ell\le s.
\]
特别地 \(u_h v_\ell\le m\)，而且至少一个宽度不超过 \(d\)。

证明取两层中最小的正纤维大小 \(x,y\)。由循环谱对的交叉整除 \(m\mid xy\)，可分配素因子使 \(m=rs,\ s\mid x,\ r\mid y\)。于是 \(u_h s\le u_h x\le m\)，列侧同理。这个论证要求整除对任意两纤维成立，因为最轻纤维分别在两个树上选取。参见 [Height.rectangle](../Lean/FugledeHeight.lean) 与 [Width.cut](../Lean/FugledeWidth.lean)。

## 二、分开取整

设 \(S\subseteq\{0,\ldots,a-1\}\)，\(b,c\) 为正整数，且对每个 \(k\in S\) 有
\[
 u_{k+1}-u_k\ge b,\qquad v_{a-k}-v_{a-1-k}\ge c .
\]
则
\[
 \boxed{|S|\le 1+\left\lfloor\frac{d-1}{b}\right\rfloor+
                     \left\lfloor\frac{d-1}{c}\right\rfloor.}
\]

取 \(U=\{k\in S:u_{k+1}\le d\}\)，\(V=\{k\in S:v_{a-k}\le d\}\)。将 \(u\) 截至 \(d\) 后对各次增量求和得到 \(b|U|\le d-1\)。将 \(V\) 反向编号后同理得到 \(c|V|\le d-1\)。若 \(i<j\) 都不在 \(U\cup V\)，则
\(i+1+a-j\le a\)，而 \(u_{i+1},v_{a-j}\) 都大于 \(d\)，与整数矩形矛盾。故至多余下一次跃升。证明对任意满足 \(m=rs\Rightarrow\min(r,s)\le d\) 的正整数 \(d\) 成立。参见 [Width.count](../Lean/FugledeWidth.lean)。

若两树都至少有一个父节点分出全部 \(p\) 个子节点，则两侧净增量各至少 \(p-1\)。对这类相向层有
\[
  |S|\le H(p,m)=1+2\left\lfloor\frac{d-1}{p-1}\right\rfloor .
\]
两次取整不可在推导中合并为一次而仍保证同一精度。以 \(m=45,p=3,d=5\) 为例，上界为 \(5\)。取 \(m=36,p=3,d=6\) 时也得 \(5\)，合并取整只能给出 \(6\)。对一般素数，仅有两树同时分叉时应取 \(b=c=1\)，此时上界 \(2d-1\)。参见 [Binary.both_card](../Lean/FugledeWidthBinary.lean)。二进制时两种分叉条件等价。

## 三、实际谱对的压缩

令 \(N=p^a w\)，\(p\nmid w\)，\(e=v_p(m)\)，使用标准指数本原根。以下界只依赖 \(p,m\)，与 \(a\) 无关。
\[
 F(p,m)=
 \begin{cases}
  H(p,m),&p=2,\\[2pt]
  \min\!\left(H(p,m),\left\lfloor
       \dfrac{me+p(p-1)e}{p^2}\right\rfloor\right),&p>2.
 \end{cases}
\]

存在至多 \(F(p,m)\) 个必须保留的指定位置，保留含这些位置的任一递增子列均可得到正交短矩阵。行侧每一保留位可任意加上其**原有全部低位**的函数，结果模 \(p\)；频率侧先取 \(y_j\equiv w^{-1}B_j\bmod p^a\)，随后打包相应反向位置。与 \(p\) 互素的横向矩阵不变。具体地若保留 \(k_0<\cdots<k_{n-1}\)，新行标、频标分别为
\[
 V_i=\sum_{t<n}p^t([A_i]_{k_t}+f_{k_t}(A_i\bmod p^{k_t})\bmod p),
 \qquad
 Y_j=\sum_{t<n}p^{n-1-t}[y_j]_{a-1-k_t},
\]
其中行侧括号内的加法整体模 \(p\)，\([x]_k\) 是第 \(k\) 位。令 \(p^a b_j\equiv B_j\bmod w\)。短矩阵为
\[
  \bigl(\exp(2\pi i A_i b_j/w)\exp(2\pi i V_iY_j/p^n)\bigr)_{ij}.
\]

* 在奇素数处，取 [Blocks](Blocks.md) 的全部活跃层。正共同重数迫使对应父格两侧各有完整的 \(p\) 个孩子。由第二节和总估值预算即得上界。
* 在二进制处，保留两个树同时分叉的全部相向层。对首次分开的行对，用相反深度的列父节点分组。短矩阵与原矩阵的两行相位比之商在每组内恒定，原行内积在每组内都为零。若两行在该坐标始终相同，相位比保持不变。参见 [Binary.reduction](../Lean/FugledeBinary.lean)。这里没有使用二阶 Hadamard 掩模刚性。

参见 [Width.bounded](../Lean/FugledeWidthTrial.lean)。只保留指定位置后，[Width.trials](../Lean/FugledeWidthTrial.lean) 还给出两个不同量词次序的结论。所用位移可以不同。

1. 给定任意复行权族 \(W\)，可选一次位移，若短行列表通过该族的纯阶配额与加权消失检验，则原列表也通过。
2. 给定 \(D\subseteq\mathbb Z_w\)，可选一次位移，使对**每个** \(C\subseteq\mathbb Z_{p^n}\)，若短行列表与 \(C\times D\) 唯一平铺，则原列表在 \(\mathbb Z_N\) 中平铺。

两者的选择步骤见 [Reflection](Reflection.md)。第二项中的 \(D\) 先于位移选定。一般短谱集存在某个平铺补集，尚不足以推出这个命题的前件。

## 四、额外的模计数引理

对 \(r\) 进制前缀树，设叶列表为 \(F:Y\to\mathbb N\)，允许重复。若辅助整数 \(q\nmid |Y|\)，令 \(G\) 为深度 \(0\le k<a\) 中，每个父节点的 \(r\) 个子计数模 \(q\) 均相同的那些深度。则
\[
 r^{|G|}\le |Y|.
\]
实际上从任意计数非零模 \(q\) 的节点出发，每个下一层至少有一个计数非零模 \(q\) 的子节点，在 \(G\) 上则有 \(r\) 个。从叶层反向归纳即可。形式化中 \(r\) 为素数，\(q\) 无须为素数。参见 [Three.good_bound](../Lean/FugledeWidthTree.lean)。


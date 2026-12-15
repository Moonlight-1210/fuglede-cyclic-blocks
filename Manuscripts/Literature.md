# 有限循环群谱集推出平铺的文献边界

核对日为 2026 年 12 月 15 日。日期以作者页面、提交历史或仓库提交记录为准。这里区分作者报告、读到的定理陈述和本机重编。只重编本项目的 Lean 4.33.1 代码。外部项目均未计入本机通过数。

## 指定的六项

| 原始材料 | 核对到的范围 | 和本项目的关系 |
| --- | --- | --- |
| [Hu Tan、Ying Zhang，2610.02218](https://arxiv.org/pdf/2610.02218) | 平方自由群阶。Lemma 2.2 和 Theorem 2.3 从相位比较与 Gram 矩阵消去不整除基数的奇素数 | 共同非对角项和不整除时的消去已有先例 |
| [Zi-Jian Song、Wei-Jie Wang，2611.38476](https://arxiv.org/pdf/2611.38476) | 两素数幂群的谱集推出平铺。作者从极小反例和极大谱对入手 | 用作范围对照，不把两素数结论列为成果 |
| [Shilei Fan、Gergely Kiss，2612.15147](https://arxiv.org/pdf/2612.15147) | Theorem 1.2 处理两素数幂群的正定弱平铺。Theorem 1.3 的例子位于阶 324000 的群，大小 10800 | 反例针对正定弱平铺。它没有给出谱集不平铺 |
| [Jitendra Prajapati，2609.22280](https://arxiv.org/pdf/2609.22280) 和 [作者代码](https://github.com/infinityscroll/coven-meyerowitz-t2) | 整数平铺的 T2 必要性声明，附 Lean 4.23.0 项目说明 | 下文反射论证直接以压缩族满足 CM 条件为前提，未调用该项目 |
| [Chunlin Li 等，2609.14026](https://arxiv.org/pdf/2609.14026) | Theorem 1.1 的整数平铺刻画，Theorem 3.3 涉及最低位切片与共同补集 | 只处理平铺已知时的方向，不能代替从谱性起步的论证 |
| [Hexagon 2612.00680v2](https://hexagonmath.org/pdf/2612.00680v2) 和 [配套代码](https://github.com/kbtit25/fuglede-zp2q2r-lean) | v2 署名鼠田源五郎，处理 \(P^2Q^2R\) 的所有排列与奇偶情形。§3 有切片振荡引理，§4.1 有奇素数幂删除，§4.2 已给 \(p^2q^2\) 的同谱平铺集共同补集 | 原稿所称 Long 对应 [v1](https://hexagonmath.org/pdf/2612.00680v1) 的署名。引用 v2 时按该版署名。其共同补集结果已覆盖交接笔记中的一个特例 |

## 近三日优先检索及较早的项目

以北京时间 12 月 13 至 15 日为近期窗口，另检索日期不限的 arXiv、Hexagon、GitHub、Zenodo 和作者页面。检索词包含 Fuglede、cyclic、spectral、common complements、pqr、projection、determinant、Hadamard、digit 及中文对应词。网页的收录时间未用作首发时间。GitHub 的仓库检索补出了网页检索没有明显排在前面的材料。

**优先级最高的重叠。** [Er1c0v0 的 12 月 12 日 19:10 UTC 提交](https://github.com/Er1c0v0/fuglede-cyclic-lean/commit/8c070fe0eb226259c19aba34aff22a52803c363e) 在北京时间 12 月 13 日。读过 [Statement](https://github.com/Er1c0v0/fuglede-cyclic-lean/blob/8c070fe0eb226259c19aba34aff22a52803c363e/compact/Statement.lean)、[Main](https://github.com/Er1c0v0/fuglede-cyclic-lean/blob/8c070fe0eb226259c19aba34aff22a52803c363e/compact/Fuglede/Main.lean)、[AllPowers](https://github.com/Er1c0v0/fuglede-cyclic-lean/blob/8c070fe0eb226259c19aba34aff22a52803c363e/compact/Fuglede/AllPowers.lean) 及部分依赖。项目固定 Lean 4.35.0。其量词顺序确为给定谱 \(B\)，选定一个 \(T\)，同时适用于每个合法 \(A\)。两组声明分别涵盖 \((pqr)^2\) 全部基数与 \(p^a q^b r^c\) 的固定基数 \(pqr\)。后一项包括只有一方顶阶消失的谱对。旧稿的双端消失归约可保留为独立的结构观察，不能继续把该固定基数的平铺当作尚无证明的目标。

[Trace.lean](https://github.com/Er1c0v0/fuglede-cyclic-lean/blob/8c070fe0eb226259c19aba34aff22a52803c363e/compact/Fuglede/Trace.lean) 已有公共二次缺陷给出的迹同余。Main 中的 transfer 测试所有 \(0<u\le c\) 且 \(p\mid u\) 时 \((u,c)=1\)。当 \(p\nmid c\)，它等价于本项目所写的每个真因子小于 \(p\)。若 \(d\mid c,\ p\le d<c\)，取 \(u=p(c/d)\)。反过来若测试失败，令 \(g=(u/p,c)>1\)，则 \(c/g\) 是至少为 \(p\) 的真因子。故本地 FugledeCofactor 的简短证明只列为复证。还须注意 [MiddleUnique](https://github.com/Er1c0v0/fuglede-cyclic-lean/blob/8c070fe0eb226259c19aba34aff22a52803c363e/compact/Fuglede/MiddleUnique.lean) 使用极端活跃位置和容量，不能把一层保留本身列为新思想。

[Ali Uyar 的 12 月 12 日作者页面](https://aliuyar.dev/math/fuglede-cyclic-groups-pnm-lean4/)、[论文源](https://github.com/aliuyar1234/verified-math-bounds/blob/f985e770dd5af648e6344a0302ead8e1726beefc/190-fuglede-conjecture-r1-zn/PAPER.tex) 与 [LocalMatrix](https://github.com/aliuyar1234/fuglede-cyclic-pnm-lean4/blob/main/FugledeCyclic/LocalMatrix.lean) 覆盖一素数任意幂乘平方自由因子及带大小条件的扩展。Lemma 2 是互补切割秩式，Lemma 3 在密度条件下匹配相反层。Lemma 4 在严格范数条件下比较所有 Gram 矩阵，后续选择匹配子格使基数除以 \(p\)。本地引用须区分保留全部点的压缩和每父格只取一个子格的降基数步骤。网页检索偶有 aiXiv 的编号 2612.03925，不能当成同号 arXiv 引用。

[Hexagon 2612.00957v1](https://hexagonmath.org/pdf/2612.00957v1) 与 [All8 作者仓库](https://github.com/kbtit25/fuglede-all8-lean) 在 \(p^2q^2r^2\) 的 \(pqr\) 基数下假设 T1。另查 [Jiahui Liang 平方自由群阶项目](https://github.com/LingYi-Liang/squarefree-fuglede-lean)、[平面反例项目](https://github.com/xhao0307/fuglede-counterexample-lean)、[Malikiosis 的结构研究](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/on-the-structure-of-spectral-and-tiling-subsets-of-cyclic-groups/C88B90F8C33116A63C5261E8B6289FBE) 和 [formal-conjectures 的一维命题](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Fuglede.lean)。最后一项本机源码中仍是待证命题。本项目没有导入它。

## 值得继续检查的差异

目前最值得独立审查的是有残余单位奇异值时的全掩模等距分解、同一素数所有父格的行列式同时分解与总估值、任意保留集合的二选一前缀平移反射，以及大于平方自由基数的条件性共同补集。对这些内容未作优先权保证。检索结果和外部代码陈述不等价于数学审稿或端到端本机核验。

## 12 月 15 日追加核对

12 月 14 日的 [Svyable/500 第 39 号合并请求](https://github.com/Svyable/500/pull/39) 中，primary spectrum 取掩模的素数幂圆分因子集。其共同补集等价判据从各自已能平铺的整数集出发。这里的共同补集问题给定的是同一列谱 \(B\)，对全部以 \(B\) 为 Fourier 谱的行集要求同一个补集。两种前提和量词需要分别核对。该项目同时涉及 [素数基数的刚性](https://github.com/Svyable/500/pull/32)。

[Hexagon 2612.01247v1](https://hexagonmath.org/pdf/2612.01247v1) 讨论非交换代数上的 Hadamard 矩阵，摘要涉及商投影、量子置换、交换性和变形。这里只核对了摘要及部分文本。全文比对需要区分矩阵元本身是酉元的假设和本项目对标量掩模下分块算子的假设。

对 [Windows](Windows.md) 中的乘积谱，还应比较 [有限循环群直积中的方盒谱](https://arxiv.org/abs/1602.03165)、[测度之谱的平铺性质](https://arxiv.org/abs/1210.8340) 和 [Lagarias 与 Wang 的普适谱](https://websites.umich.edu/lagarias/doc/fuglede.pdf)。方盒情形与差集避零的基本填充论证不能计作独创。进一步比对应关注仅要求一个因子有避零窗、余因子仅要求满谱有共同补集时的组合规则。

本次读取的部分 arXiv 列表只显示至 12 月 14 日。检索结果受索引收录、时区和仓库可见性限制。没有检到同一定理不足以判定首创。

## 固定基数与混合基数的对照

[固定基数的归约](FiniteReduction.md) 把所有正整数群阶上的谱集 CM 检验压到一个显式模数上。相关检索组合还包括 fixed cardinality、bounded conductor、finitely many cyclic groups、height、Mann、decision procedure 和 finite reduction。比较时需要分别核对只关于一种给定谱矩阵的降阶、有限个群阶的归约、单个模数的归约、带显式估计的可执行判定，以及从判定为真到平铺的方向。这里没有认定这些层次中的任何一个享有优先权。尤其应防止把有穷可判定理解成小基数以外的穷举在算力上可行。

近期新增的检索对象包括 [Fang & Fox 的 180 阶结果](https://github.com/ShadowAlzazel/Fang-and-Fox-Lemma-Office/tree/main/results/fuglede-dim1)、[Research1 的素数幂项目](https://github.com/ConfusedDuckCollectibles/Research1/tree/main/breakthroughs/fuglede-prime-power) 和 [有限群平铺项目](https://github.com/0thernes/fuglede-spectral-tiling-frontier)。只核对了这些仓库的索引或项目说明。伴随正定函数、一般有限群和直积群上的例子需要检查对象与群结构，不能据标题推断存在有限循环谱集不平铺。

[混合基数](ThreeMixed.md) 与 [横截谱](ThreeTransversal.md) 的条件可与 [Uyar 作者项目](https://github.com/aliuyar1234/fuglede-cyclic-pnm-lean4) 的指定基数部分逐项比较。设 \(N=2^u r^a d\)，\(m=r^e d\)，且 \(r,d\) 奇、互素。其指定基数结论中 \(2^u<r\) 与这里不限制 \(u\) 而要求 \(d<r\) 的区域有交有别。对 \(d=s>r\) 为素数的横截谱结论，仍需核对其他来源中的谱形状条件。素数幂基数共同补集可以对照 Malikiosis 第 6.1 定理的证明和现有奇因子删去结果，详见 [ThreeUniversal](ThreeUniversal.md)。这些比较只界定本次阅读所能确认的范围。

# Hadamard masks in a star algebra and on cyclic Fourier minors

Companion to Sections 2–5 of *Fourier blocks in cyclic spectral pairs*. The algebraic direct sum and the local determinant are proved in Lean in the namespace `Fuglede.Blocks`. Here \(x^*\) denotes the involution. All sums and index sets in this note are finite.

## 1. A dimension-free form of the splitting

Let \(R\) be a unital complex star algebra, \(I\) a set of size \(b\ge3\), and \(P_i,S_j\) two self-adjoint orthogonal decompositions of the unit. Zero projections are allowed. Put
\[
 M(Z)=\sum_{i,j}z_{ij}P_i W S_j,\qquad B_j=\sum_i H_{ij}P_i.
\]
Assume that \(H\) has unimodular entries and orthogonal rows and that \(M(H^\sigma)\) is unitary for every column permutation \(H^\sigma_{ij}=H_{i,\sigma(j)}\). No involution positivity, finiteness of the algebra or dimension function is required.

**Theorem.** There exist self-adjoint projections \(Q,E_{ij}\), and elements \(L_i,T_j,V_{ij}\), with the following properties.

* The output frame consists of the \(L_i\) with source \(Q\) and the \(E_{ij}\) with source \(E_{ij}\). Its columns have orthogonal ranges and \(L_i L_i^*+\sum_j E_{ij}=P_i\).
* The input frame consists of the \(T_j\) with source \(Q\) and the \(V_{ij}\) with source \(E_{ij}\). Its columns have orthogonal ranges and \(T_j T_j^*+\sum_i V_{ij}V_{ij}^*=S_j\).

An element \(x\) with source \(e\) satisfies \(x e=x\) and \(x^*x=e\). Orthogonality of different columns means \(x^*y=0\). In these two frames every scalar matrix \(Z\) acts by
\[
 M(Z) T_j=\sum_i b^{-1/2}z_{ij}L_i,\qquad
 M(Z)V_{ij}=z_{ij}E_{ij}.
\]
These equations describe an actual orthogonal direct sum for bounded operators on a Hilbert space. In finite dimension, choose any orthonormal basis in the range of \(Q\) and one in each range of \(E_{ij}\). The two frames carry these bases onto orthonormal bases within the prescribed groups. The matrix is \(Z/\sqrt b\otimes I_d\) and the direct sum of \(z_{ij}I_{r_{ij}}\), where \(d=\operatorname{rank} Q\) and \(r_{ij}=\operatorname{rank} E_{ij}\).

**Proof.** Write \(U_j=WS_j\), \(G_j=U_jU_j^*\). The identity \(M(H)S_j=B_j U_j\) and unitarity of \(B_j\) imply \(U_j^*U_j=S_j\). In particular \(G_j\) is a projection. The \(i,t\) corner of \(M(H^\sigma)M(H^\sigma)^*\) gives
\[
 \sum_j H_{i,\sigma(j)}\overline{H_{t,\sigma(j)}} P_iG_jP_t=P_iP_t .
\]
For distinct \(i,t\) the coefficients sum to zero and are nonzero, hence are nonconstant. Comparing transpositions gives equality of \(P_iG_jP_t\) for all \(j\). Thus \(G_j=D_j+C\) with \(D_j=\sum_i P_iG_jP_i\), \(\sum_jD_j=1\), and \(C\) common and off-diagonal. Section 2 of the base paper gives \(D_j C=C D_j=q C\) for \(q=1/b\).

One can now recover the common projection **directly** by
\[
 Q=(1-q)^{-1}G_j C=(1-q)^{-1}(qC+C^2).
\]
This is independent of \(j\), self-adjoint and satisfies \(G_jQ=QG_j=Q\). From \(D_jQ=qQ\) we get \(CQ=(1-q)Q\), so \(Q^2=Q\). In addition
\[
 Q=C+(1-q)^{-1}(D_j-D_j^2).
\]
Consequently \(F_j=G_j-Q\) is a projection commuting with every \(P_i\) and orthogonal to \(Q\).

The other unitary identity gives \(G_jB_j^*B_kG_k=0\) for \(j\ne k\). Multiplying by \(F_j,F_k\) at the ends and cancelling the commuting unitaries yields \(F_jF_k=0\). Multiplying instead by \(Q\) at both ends and including the diagonal case gives
\[
 \sum_t \overline{H_{tj}}H_{tk}\,QP_tQ=\delta_{jk}Q .
\]
Fix \(i,j\), multiply by \(\overline{H_{ik}}\) and sum in \(k\). By row orthogonality and cancellation of \(\overline{H_{ij}}\), **\(bQP_iQ=Q\)**. This is the step that removes the earlier dimension argument and also works in an infinite-dimensional algebra.

Set \(L_i=\sqrt b\,P_iQ\), \(T_j=U_j^*Q\), \(E_{ij}=P_iF_j\), \(V_{ij}=U_j^* E_{ij}\). Their source and orthogonality relations follow from the identities just proved. Completeness follows by summing \(P_iG_jP_i\) over \(j\) and \(U_j^*(Q+\sum_i E_{ij})U_j\) over the displayed summands. Finally
\[
 P_i U_j=b^{-1/2}L_iT_j^*+E_{ij}V_{ij}^* .
\]
This proves the theorem. The proof uses the full permutation hypothesis only to establish the common off-diagonal entries.

## 2. The determinant without a choice of compatible bases

For a finite matrix idempotent \(Q\), choose a factorization \(Q=YZ\), \(ZY=1_d\), using a basis of the image. Let \(D_i L_j=\delta_{ij}Q\), \(L_iQ=L_i\). Then for every \(b\)-square matrix \(A\) over the same field,
\[
 \det\!\left(1+\sum_{i,j}(A-1)_{ij}L_iD_j\right)=(\det A)^d .
\]
Indeed form the block row with entries \(L_iY\) and the block column with entries \(\sum_j(A-1)_{ij}ZD_j\). Their product is the increment on the left, and their reversed product is \((A-1)\otimes I_d\). Apply \(\det(1+BC)=\det(1+CB)\). For pairwise annihilating idempotents \(E_u\) the corresponding formula is
\[
 \det(1+\sum_u(z_u-1)E_u)=\prod_u z_u^{\operatorname{rank}E_u}.
\]
Both lemmas work over arbitrary fields, including when some \(z_u=0\).

In the mask theorem, take the first operator with \(A=Z/\sqrt b\), \(D_j=L_j^*\), then the second with the \(E_{ij}\), and multiply by the fixed map
\[
 J=\sum_j L_jT_j^*+\sum_{i,j}E_{ij}V_{ij}^* .
\]
The result equals \(M(Z)\). This proves the local determinant identity with \(c=(\det J)b^{-bd/2}\). Nonvanishing also follows at once by evaluating at \(H\).

**Uniqueness from one rank.** Erasing the phases gives the original matrix \(W\). Let \(L=b^{-1/2}\sum_iL_i\). The output support of \(W\) is
\[
 R_0=LL^*+\sum_{i,j}E_{ij}.
\]
Indeed \(W T_j=L\), \(W V_{ij}=E_{ij}\) and \(R_0 W=W\). For each fixed \(t\) the formula \(R_0=W(T_t L^*+\sum_{i,j}V_{ij})\) proves the opposite image inclusion. Since \(L^*L=Q\), this gives
\[
 \operatorname{rank}(W)+(b-1)d=m .
\]
Here \(m\) is the size of the square matrix. Thus \(d\) and then all \(r_{ij}\) are uniquely determined by \(W,P,S\). See `Form.rank_loss` and `Form.unique` in `FugledeBlocksLoss.lean`.

## 3. A parent as an ambient operator

Let \(P_i\) now decompose \(A\), and \(S_j\) decompose \(B\), with \([P_i,B]=[A,S_j]=0\). Then \(D=AB=BA\) is a projection. The two resolutions within \(D\) are \(P_iB\) and \(S_jA\). Their products and triple products are **exactly** \(P_iS_j\) and \(P_iS_jP_t\). Assume for every \(i\ne t\) that
\[
 \overline{H_{ij}}H_{tj}P_iS_jP_t
\]
is independent of \(j\). Define \(M_g(Z)=\sum_{ij} Z_{ij}\overline{H_{ij}}P_iS_j\). The corner relations give \(M_g(H^\sigma)M_g(H^\sigma)^*=D\) for every permutation. In finite dimension an isometric frame \(Y\) with \(YY^*=D\) reduces this to a square unitary mask theorem on the range. Using the rectangular determinant identity again,
\[
 \det(1-D+M_g(Z))=\det(Y^* M_g(Z)Y)
    = c_g(\det Z)^{d_g}\prod_{ij} Z_{ij}^{r^g_{ij}},
\]
\[
 \operatorname{rank}D=b d_g+\sum_{ij}r^g_{ij},\qquad
 \operatorname{tr}(P_iS_j)=r^g_{ij}+d_g/b .
\]
The zero parent is included. In particular the determinant on the ambient space is normalized by the identity on the orthogonal complement, with no extra power of any mask variable.

## 4. Scope and related work

The starting off-diagonal comparison is connected to [Tan–Zhang](https://arxiv.org/abs/2610.02218). For recent formal work on local identities and trace restrictions, see the separate literature review, especially Ali Uyar's `FugledeCyclic/LocalMatrix.lean` and `Er1c0v0/fuglede-cyclic-lean`'s `compact/Fuglede/Trace.lean`. No priority claim is made for the anticommutator, the common entries, or trace congruences.

The Lean statements of Sections 1–3 are in `FugledeBlocks.lean` (common projection and uniform compression), `FugledeBlocksForm.lean` (both frames and their action), `FugledeBlocksDet.lean` (matrix units), `FugledeBlocksFactor.lean` (mask determinant), `FugledeBlocksCorner.lean` (compression) and `FugledeBlocksParent.lean` (ambient children). The partial-isometry equations are the formal direct-sum convention. They avoid encoding the same statement by an arbitrary enumeration of basis vectors.


## 5. From cyclic row sums to the complete reduction

The theorem `Fuglede.Blocks.cyclic_reduction` in `FugledeBlocksTheorem.lean` uses a common nonempty finite index set \(X\) of cardinality \(m\) for the two lists \(A,B\) of natural numbers. The input consists of
\[
 N=p^a w>0,\quad p\text{ prime},\quad p>2,\quad p\nmid w,\quad
 0\le A_i<N,\quad
 \sum_j\zeta_N^{A_iB_j}/\zeta_N^{A_tB_j}=0\ \ (i\ne t),
 \qquad \zeta_N=e^{2\pi i/N}.
\]
Repeated residues on either side are ruled out by the matrix conditions. The frequency list can use arbitrary nonnegative representatives. The object `Reduction` selects integers \(y_j,b_j\) with
\[
 B_j\equiv w y_j\pmod {p^a},\qquad B_j\equiv p^a b_j\pmod w .
\]
Then \(U_{ij}=\zeta_N^{A_iB_j}=(A_0)_{ij}\zeta_{p^a}^{A_i y_j}\), where \((A_0)_{ij}=\zeta_w^{A_i b_j}\). The matrix \(U\) here is unnormalized and \(V=U^{-1}=m^{-1}U^*\).

Number the digits from zero. For fixed \(h+\ell+1=a\), let \(P_i\) select \(A\equiv u+p^h i\bmod p^{h+1}\), and let \(S_j\) be \(U\) times the coordinate projection selecting \(y\equiv v+p^\ell j\bmod p^{\ell+1}\), times \(V\). In terms of \(B\) this selects the residue \(wv+p^\ell wj\). This choice of labels is essential for the phase. The two ambient cuts of Section 3 commute by `scaled_commuting`, which uses the cyclic restricted-sum theorem.

For two rows in distinct children \(i,t\), write \(A_x+N-A_z=p^h d\). Then \(p\nmid d\) and \(d+t\equiv i\pmod p\). The filter theorem `Cyclic.edge_response` shows that their \(j\)-restricted inner product is the \(0\)-restricted one times \(\zeta_p^{dj}\). Thus
\[
 \overline{\zeta_p^{ij}}\,\zeta_p^{tj}\,P_i S_j P_t
\]
is independent of \(j\). This is `cyclic_common` followed by the frequency relabelling in `scaled_common`. The reference masks used by the digit reconstruction differ from the Fourier mask by row factors, which preserve this property. `grid_common` checks the factors explicitly. `cyclic_parent` therefore applies Section 3 to the actual cyclic minor. In particular,
\[
 p\left|A_{u,i}\right|\left|B_{wv,j}\right|=m\,(p r^g_{ij}+d_g)
\]
with the same \(d_g\) for all children of this parent. Here the second set is defined by the residue \(wv+p^\ell wj\) just described.

For fixed \(h\) the parents have pairwise orthogonal supports. Unused labels have zero support. The ambient layer is
\(1+\sum_{g\text{ at }h}(M_g(Z_g)-D_g)\).
Its determinant is the product of the determinants of \(1-D_g+M_g(Z_g)\). The ordered layers act on the full character matrix with one path of labels per entry. The precise path equality is `Fuglede.Digits.grid_chain`. The theorem `Fuglede.Blocks.join` combines the local determinants, support products, row and column counts, and crossed divisibility. The final entry theorem supplies the actual product coordinates and discharges the path identity. It does not assume a determinant factorization or a family of unitary twists.

Two details of the convention matter in interpreting this theorem.

1. The independent mask factors include all the lower row phases of the original \(p\)-coordinate. The coefficients of the masked matrix before inserting variables are entries of \(A_0\). The identity is pointwise for every complex mask, including singular masks. The integer-coefficient argument uses a univariate specialization, as explained in [the digit notes](Digits.md). The certified constant is a nonzero algebraic integer.
2. The same \(d_g,r^g_{ij}\) serve simultaneously for the determinant, ranks, total valuation, and deletion. The fields `Reduction.deletion` and `Reduction.small` apply to arbitrary strictly increasing lists of retained positions, with new row digits translated modulo \(p\) by arbitrary functions of the original lower prefix. On deleting a level supporting \(d_g>0\) the shorter matrix is singular. If all deleted levels have \(d_g=0\), it is Hadamard for every such translation. `Reduction.injective` then proves injectivity of both residue lists modulo \(p^{\#\text{retained}}\) and \(w\). `Reduction.one_level` gives at most one coupled level when \(m<p^2\). `Reduction.delete_all` gives orthogonality on \(A_0\) if \(p\nmid m\).

## 6. Two upper bounds on the number of retained positions

Let \(L\) count the levels with at least one positive \(d_g\). Write \(e=v_p(m)\). Let \(V\) be the set of levels where some \(d_g\) is prime to \(p\); all positive \(d_g\) on the remaining \(L-|V|\) levels are at least \(p\). On selecting one parent in each level of \(V\), the trace identity gives
\[
 v_p(s_g)+v_p(t_g)=e-1
\]
for any chosen row and column child counts \(s_g,t_g\). At two levels \(g<h\), crossed divisibility gives \(v_p(s_g)+v_p(t_h)\ge e\). Thus the row valuations decrease strictly along \(V\), and \(|V|\le e\). Combining this with the total determinant bound gives
\[
 pL-(p-1)|V|\le\sum_g d_g,\qquad
 \boxed{p^2L\le me+p(p-1)e}.
\]
The counting proof is `Reduction.budget` in `FugledeBlocksBudget.lean`.

A second bound uses only the divisor gap and the two projected trees. Every positive \(d_g\) forces all \(p\) row children and all \(p\) column children of that parent to be occupied. Consequently the counts of occupied residues in the two opposite trees each increase by at least \(p-1\) at that crossing. The column tree here uses the native \(B\) labels, so its \(p\) distinct children are labelled with the unit \(w\). This is `Reduction.widths`. If every factorization \(m=rs\) satisfies \(\min(r,s)\le D\), then
\[
 \boxed{(p-1)L\le 2(D-1)+(p-1)}.
\]
One may take \(D\) to be the largest divisor of \(m\) at most \(\sqrt m\). This is `Reduction.height_bound` in `FugledeBlocksHeight.lean`, applying `Fuglede.Height.double_height` to the actual active levels.

These are single-prime conclusions with no restriction on the number of other prime factors of \(N\). They do not justify simultaneous independent substitutions across different primes. In particular the deletion theorem alone supplies no tiling lift through a nonhomomorphic digit map. A separate common-complement or compatible translation argument is required. No general spectral-to-tiling implication is asserted here.



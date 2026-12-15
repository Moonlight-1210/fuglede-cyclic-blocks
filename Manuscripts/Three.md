# A common digit box for spectra of three-prime transversals

15 December 2026. Research note. All the arguments concern finite groups. Theorem 2 is verified in Lean from raw cyclic Fourier sums. Theorem 1 has a mathematical proof and partial Lean coverage.

## Statement

Let \(p,q,r\) be distinct primes, in no specified order. Write
\[
 P=p^\alpha,\qquad Q=q^\beta,\qquad m=PQr,\qquad
 G=\mathbb Z_{p^a}\times\mathbb Z_{q^b}\times\mathbb Z_{r^c},
 \quad a\ge\alpha\ge1,\quad b\ge\beta\ge1,\quad c\ge1.
\]
Call \(B\subset G\) a transversal if its reduction modulo \((P,Q,r)\) is bijective. Use the product character pairing and nonnegative standard representatives for each coordinate. Put
\[
 T=[0,p^{a-\alpha})\times[0,q^{b-\beta})\times[0,r^{c-1})
\]
with integer entries. In the next hypotheses \(\mathbb N_0\) contains zero.

**Theorem 1.** Suppose
\[
 P\notin q\mathbb N_0+r\mathbb N_0,\qquad
 Q\notin p\mathbb N_0+r\mathbb N_0,\qquad
 \min(P,Q)\le pq. \tag{H}
\]
If \(B\) is a transversal, then \(A\oplus T=G\) for **every** spectrum \(A\) of \(B\). More precisely, each nonzero difference in \(A-A\) has a coordinate of order in one of the following lists, for its corresponding prime
\[
 p,\ldots,p^\alpha;\qquad q,\ldots,q^\beta;\qquad r.
\]
Here each ellipsis includes only powers of the indicated prime. The same \(T\) works for every transversal \(B\) with these parameters.

For example \(m=2^2\,3^2\,11=396\) works in \(\mathbb Z_{2^a3^b11^c}\) for \(a,b\ge2,\ c\ge1\), including \(a=b=c=3\). More generally, \(r>\max(P,Q)\) suffices for the first two conditions, and \(P=p^2\), \(p<q\) suffices for the third. A further easy case is when \(r\notin p\mathbb N_0+q\mathbb N_0\) as well. In this case the last condition of (H) can be omitted.

The known project [Er1c0v0, fuglede-cyclic-lean](https://github.com/Er1c0v0/fuglede-cyclic-lean) gives statements with no transversal condition at cardinality \(pqr\) for arbitrary exponents and at arbitrary cardinality in the group of order \((pqr)^2\). The intended range of interest here has a repeated prime in the cardinality and some ambient exponent above two. The transversal assumption is substantial. We make no priority claim or claim that those broader project proofs have been replayed here.

## Local Fourier facts

Write \(B[d]=0\) if the sum over \(B\) vanishes at a character of order \(d\). In a cyclic group all characters of the same order are conjugate over \(\mathbb Q\), so this is independent of the chosen character. Write \(p^i\) for a *high* order if \(i>\alpha\), and similarly \(q^j\) for \(j>\beta\), \(r^k\) for \(k>1\). An order equal to one is called trivial.

We will repeatedly use the following restriction rule. If a vanishing sum has a factor of order \(p^i\), restriction to any prescribed residue modulo \(p^s,\ s<i\), still gives zero. Indeed the indicator is a linear combination of characters of orders dividing \(p^s\). Multiplying the original character by each such character leaves its order unchanged. The same applies simultaneously at different primes. This argument works for multisets. For a single prime, vanishing at order \(p^i\) makes the counts among the \(p\) children of each residue modulo \(p^{i-1}\) equal. This follows either from character inversion on that digit or the minimal polynomial \(1+X+\cdots+X^{p-1}\). The same conclusion holds for signed integer counts.

For a zero at two prime powers \(p^i q^j\), fix residues modulo \(p^{i-1},q^{j-1}\). Let \(C_{st}\) count the two remaining digits. Its Fourier transform on \(\mathbb Z_p\times\mathbb Z_q\) vanishes when both frequencies are nonzero, by the restriction rule and conjugation. Thus
\[
 C_{st}+C_{uv}=C_{sv}+C_{ut}.
\]
Choose \(u\) minimizing the entries in column \(v\). Then \(C_{st}=a_s+b_t\), with \(a_s=C_{sv}-C_{uv}\ge0,\ b_t=C_{ut}\ge0\). This is a decomposition into full \(q\)- and \(p\)-lines with integer weights. In particular any sum of the masses of these arrays belongs to \(p\mathbb N_0+q\mathbb N_0\).

By restricting to the low transversal digits for every high coordinate we obtain the following exclusions.

* Three high orders cannot give a zero since one point remains.
* A lone high order cannot give a zero. For example at \(p^i\) each residue modulo \(P\) contains \(Qr\) points and \(p\nmid Qr\).
* A pair of high orders involving \(r^k\) cannot give a zero by the two semigroup exclusions in (H). For instance fixing low \(P,r\) at order \(p^ir^k\) leaves \(Q\) points.
* The only possible zero involving high orders and otherwise trivial coordinates has order \(p^i q^j\). In this case fixing low \(P,Q\) leaves \(r\) points, so \(r\in p\mathbb N_0+q\mathbb N_0\). Both types of lines must occur, since \(p,q\nmid r\). In particular \(r>p,q\).

The first three facts already prove the easy case stated after the theorem. For the rest assume \(B[p^i q^j]=0\) for at least one high pair. By interchanging \(p,q\), take \(Q\le pq\).

## Incompatible zeros from sibling counts

**Lemma 1.** If \(B[p^i q^j]=0\) for a high pair, then
\[
 B[p^i r]\ne0,\qquad
 B[p^{i'}q^{j'} r]\ne0
 \quad\text{for all }i'\ge i,\ j'>\beta
 \tag{1}
\]
whenever the stated orders divide the group order.

Fix a residue modulo \(P\). For \(z\in\mathbb Z_r\) and a prefix \(u\bmod p^{i-1}\) extending that residue, let \(M_z(u,s)\) be the number of points above this prefix with \(p\) child \(s\) and residue \(z\bmod r\). Each slice has mass \(Q\). For each fixed low \(Q\)-residue the two-prime box decomposition applies. On summing out the \(q\) digit, the contribution of a \(q\)-line is a multiple of \(q\), while a \(p\)-line contributes equally to \(p\)-siblings. Consequently
\[
  \sum_z M_z(u,s)\equiv \sum_z M_z(u,t)\pmod q
\]
for every \(u,s,t\). Moreover for some \(u\) all these sums are positive because a \(p\)-line occurs.

Suppose \(B[p^i r]=0\). Restrict as before to the chosen low \(P\)-residue. The \(p^i\)-root sums in the \(r\) slices must all be equal, by inversion in the \(r\) coordinate. Their pairwise differences therefore have zero \(p^i\)-sum. Thus
\[
 M_z(u,s)-M_z(u,t)
\]
is independent of \(z\). Choose for each \(u\) a minimizing child \(t(u)\) in one slice. It minimizes in every slice. Write
\[
 M_z(u,s)=D(u,s)+M_z(u,t(u)).
\]
The congruence above gives \(q\mid rD(u,s)\), hence \(q\mid D(u,s)\). Since one prefix has all child totals positive, some slice \(z\) has \(K=\sum_u M_z(u,t(u))>0\). Its size is \(Q=\sum_{u,s}D(u,s)+pK\). Thus \(q\mid K\), giving \(pq\le pK\le Q\le pq\), contrary to \(p\nmid Q\).

For the second assertion suppose \(B[p^{i'}q^{j'}r]=0\) and fix low \(P,Q\). Each \(r\)-slice consists of one point. Hence the \(p^{i'}q^{j'}\) phases coincide across all \(r\) slices. Since the two root orders are coprime, the \(p^{i'}\) phases separately coincide and so do the \(p^i\) phases. Now \(B[p^i q^j]=0\) on the same \(r\) points would imply a vanishing \(q^j\)-sum of length \(r\), which is impossible. This proves (1).

## Packing by leading digits

For a \(p\)-coordinate take its leading \(\alpha\) digits, namely \(\lfloor x_p/p^{a-\alpha}\rfloor\). Use the analogous convention at \(q\) and the single leading digit at \(r\). Fix the \(p,q\) labels of points of \(A\), obtaining a cell \(S\). Two unequal \(p\)-coordinates in this cell differ by an element of high \(p\)-order, and likewise at \(q\). A difference of high \(r\)-order is excluded by the local Fourier facts and spectrality. All points therefore agree modulo \(r^{c-1}\). Within the cell equality of the leading \(r\) digit is the same as equality of the full \(r\)-coordinate.

Suppose two distinct points \(x,y\) in this cell have the same \(r\)-coordinate. Their difference has high orders \(p^i,q^j\), since a lone high order is forbidden. **The entire cell then has their \(r\)-coordinate.** Otherwise choose \(z\) with a different \(r\)-coordinate. Set \(d(x,y)=\log_p\operatorname{ord}(x_p-y_p)\). This is an ultrametric. At least one of \(d(x,z),d(y,z)\) is at least \(i\). If one equals \(i\), its difference with \(z\) gives one of the two forbidden orders in (1). Otherwise both exceed \(i\) and at least one endpoint differs from \(z\) at \(q\), again impossible by (1).

**Lemma 2.** Such a cell with a repeated \(r\)-coordinate has size strictly less than \(r\).

Choose one fixed low \(P,Q\) class of \(B\), containing \(r\) columns. All distinct rows of \(S\) differ at high \(p,q\) orders. By the restriction rule their character vectors on these \(r\) columns are orthogonal. Hence \(|S|\le r\). For strictness suppose equality holds. Normalize the matrix to obtain a flat unitary \(U\) of order \(r\).

Let \(h\) be the first varying \(p\) digit on \(S\), numbered from the least significant digit starting at 1. Some two distinct rows agree at that digit because \(r>p\). On those rows the \(p\)-order is at most \(p^{a-h}\). The chosen columns cannot all have the same residue modulo \(p^{a-h}\), since the \(p\)-phase would then be constant and a pure \(q\)-sum of length \(r\) would vanish. Choose a nonempty proper column class \(J\) modulo \(p^{a-h}\), and a nonempty proper row class \(I\) at the varying digit. Two rows on opposite sides of \(I\) have \(p\)-order \(p^{a-h+1}\). Their orthogonality survives restriction to \(J\), by the same restriction rule applied to the already restricted column list. The projection onto the span of columns \(J\) thus commutes with the row projector onto \(I\). Their product is a projection with trace \(|I||J|/r\) by flatness, contradicting primality of \(r\).

There are \(PQ\) cells. Those without a repeated \(r\)-coordinate have at most \(r\) points by the \(r\)-digit count. Since \(|A|=PQr\), strictness in Lemma 2 rules out every repeated cell. All leading digit triples therefore occur exactly once.

**Why this gives a tiling.** For every \(g\in G\), the list \(g-A\) still has spectrum \(B\). The same count gives precisely one zero leading triple in that list. Equivalently there is exactly one \(x\in A\) with \(g-x\in T\). This proves the asserted direct sum. A single leading digit bijection for the original list would not justify this step. In fact any pair with only trivial or high coordinate orders can be moved into a common leading triple by first multiplying coordinates independently by units and then translating. A nonzero coordinate of order \(p^i\) becomes \(p^{a-i}\), smaller than the corresponding interval length. Unit changes preserve the order tests. This proves the stronger difference assertion as well.

## A mixed zero that really occurs

The exclusions do not say that every high mixed Fourier coefficient of a transversal is nonzero. In \(\mathbb Z_{2^3}\times\mathbb Z_{3^3}\times\mathbb Z_{11^3}\) let \(s=0,\dots,3\), \(t=0,\dots,8\), \(z=0,\dots,10\), and take
\[
 (s+4u_z,\ t+9v_z,\ z).
\]
Use four copies of the line \((0,0),(1,0)\) for \(z=0,\dots,7\), and the line \((0,0),(0,1),(0,2)\) for the last three values. The \(396\) points form a transversal and each fixed \(s,t\) has zero Fourier sum at order \(8\cdot27\). Thus a two-row orthogonal family can have a difference with only high orders. The packing proof shows it cannot extend to a full spectrum. This example concerns a proposed intermediate assertion and gives no counterexample to Fuglede.

## A fully formalized family allowing arbitrary translations

Let
\[
 N=r^{c+1}p^{h+\alpha}q^{k+\beta},\quad
 D=N/p^{h+\alpha},\quad E=N/q^{k+\beta},
 \qquad p<r.
\]
Here \(h,k,c\ge0\), and we keep the three primes distinct. Choose arbitrary integers \(F_z\) with \(F_z\equiv z\bmod r\) for \(0\le z<r\). Take
\[
 B=\{D i+E j+F_z\bmod N:0\le i<P,\ 0\le j<Q,\ 0\le z<r\}.
\]
Reduction to \(r\) first recovers \(z\). Then reduction to \(P\) and \(Q\) recovers \(i,j\), since \(D,E\) are units for their respective primes. Thus \(B\) is a transversal.

**Theorem 2.** All such \(B\) have the same common complement \(T\) for their spectra. There is no condition (H) in this result. The theorem applies for every \(h,k,c\) and arbitrary relative sizes of \(P,Q,r\). The set of shifts \(F_z\) may depend arbitrarily on \(z\). In the main Lean theorem the rows are any list of bounded standard representatives of length \(PQr\) with vanishing pairwise character inner products.

Here is a proof independent of the semigroup argument. Within one translated leading \(p,q\) cell of the row list the orthogonality sum at a row difference \(d\) factors, with \(\xi\) a primitive \(N\)-th root, as
\[
 \left(\sum_{i<P}(\xi^{d D})^i\right)
 \left(\sum_{j<Q}(\xi^{d E})^j\right)
 \sum_z \xi^{d F_z}.
\]
Neither geometric sum can vanish. For instance the first would imply that the \(p\)-order is nontrivial and at most \(P\), impossible in the chosen cell. The rows restricted to the \(r\) centres \(F_z\) remain orthogonal. All rows in the cell agree modulo \(r^c\), since otherwise restriction to each \(F_z\bmod r\) leaves a vanishing singleton.

Write \(L=N/r^{c+1}\). If two rows differ at the last \(r\)-digit, let \(w=\xi^d\). The root \(w^L\) has order \(r\). For \(1\le t<r\) the exponent \(r+Lt\) is coprime to both \(L\) and \(r\). Conjugating the zero sum by this exponent gives
\[
       \sum_{z=0}^{r-1}(w^{F_z})^r\,(w^L)^{tz}=0.
\]
Hence \((w^{F_z})^r\) is independent of \(z\).

Suppose two distinct rows with the same full \(r\)-coordinate coexist with a third on another last digit. Divide the constant powers obtained from their two differences against the third row. The phase ratio for the first two rows then has constant \(r\)-th power across the columns. Its \(L\)-th power is identically one since their \(r\)-coordinates agree. As \((L,r)=1\), this ratio is itself constant, violating orthogonality. Thus a repeated \(r\)-coordinate forces a constant \(r\)-coordinate throughout the cell. Lemma 2's prime-rank argument gives strict capacity \(<r\) in that case. Otherwise the \(r\)-digits are distinct. Applying the packing count to every translate proves the common complement.

This argument explains the need for an actual spectral matrix in the local step. Neither the presence of a single mixed zero nor the injectivity of a digit deletion suffices. The complete Lean entry point is `Fuglede.Three.translated_layers` in `FugledeThreeTranslates.lean`. It assumes no subsidiary vanishing tests or rank certificates. The proof uses only pairwise row orthogonality, so the chosen list of centres requires no further injectivity assumption.

## Exact status of the broader theorem

The modules `FugledeThree.lean` and `FugledeThreeFourier.lean` check the integer box decomposition, sibling obstruction, mixed last-digit transform incompatibility, and prime rank argument. Theorem `local_prime_capacity` starts from cyclic row orthogonality with \(r\) columns, a constant row residue modulo \(R\), and \(N=Rp^a q^b\) with \(R\) coprime to \(p\), \(p<r\) and \(q\nmid r\). It finds the splitting digit and derives the restricted sums internally.

In `FugledeThreeBridge.lean`, theorem `spectral_box` proves a common complement for actual cyclic row sums assuming a single column class of cardinality \(r\) and three spectral zero tests on \(B\) alone (`ModeTests`). It includes the two restrictions, strict rank bound, equality in the packing count and all translates. It does **not** yet derive those tests from the general transversal and semigroup assumptions (H). Theorem 2 bypasses those tests and is checked from the raw row sums.



## A checked non-extension at size 396

The Lean example uses a cyclic version of the line pattern above. Take
\[
 N=287496=8\cdot27\cdot1331,\quad D=35937,\quad E=10648,\quad
 F_z=1728z+
 \begin{cases}
 1188(z\bmod 2)&0\le z<8,\\
 1584(z-8)&8\le z<11 .
 \end{cases}
\]
The rows \(0,238249\) are orthogonal in both orders. The gap is \(1331\cdot179\equiv1\pmod{216}\). The phases of the eleven centres at order \(216\) split into four cancelling pairs and one cancelling triple. The gap itself belongs to the common complement \(T\). Hence any spectrum containing both rows would represent the gap twice in \(A+T\). In `FugledeThreeExample.lean`, `orthogonal` and `no_extension` verify both assertions for every primitive root of order \(N\), using geometric sums and Theorem 2. The full list need not be enumerated.

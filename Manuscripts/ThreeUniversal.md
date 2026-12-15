# A common complement for a prime-power factor of a spectrum

This note gives the full-strength prime-power result used in the window argument. The proof has been checked in Lean 4.33.1 with the local mathlib. It imposes no transversal condition on the final factor. The modulus may have arbitrarily many prime factors.

## Statements and quantifiers

Let \(N>0\), let \(r\) be prime, let \(e\ge0\), and let \(F\) be **any** list of \(r^e\) integers. Write \(\zeta=\exp(2\pi i/N)\). A spectrum of a list \(B\) is a list \(A\) of the same size for which
\[
       \sum_{b\in B}\zeta^{(x-y)b}=0
\]
for every two distinct row labels with entries \(x,y\). If a spectrum exists, both lists have distinct residues. We take row entries in \([0,N)\).

**Theorem 1.** A set \(M=M(N,F)\subset\mathbb Z_N\) can be fixed before choosing \(A\), such that every spectrum \(A\) of \(F\) satisfies \(A\oplus M=\mathbb Z_N\). If a spectrum exists, then \(r^e\mid N\).

**Theorem 2.** Let \(S\) be any nonempty finite list and \(L\subset\mathbb Z_N\) satisfy
\[
 |S||L|=N,\qquad
 \sum_{s\in S}\zeta^{ds}\ne0\quad\text{for all }d\in L-L .
\]
Let \(S+F\) denote the list indexed by the full product of the label sets. Then
\[
               A\oplus(L\cap M)=\mathbb Z_N
         \qquad\text{for every spectrum }A\text{ of }S+F.
\]
The residual complement \(M\) depends only on \(N,F\). It works simultaneously for every admissible choice of \(S,L\). No nonvanishing test on \(M-M\) for the mask of \(F\) is required. This covers the translated rectangular family in [Three.md](Three.md), and permits arbitrary prime powers as the final cardinality.

The statements impose a condition on the spectrum in Theorem 2. We do not prove that every cyclic spectral pair has such a factorization.

## The selected digits

Put \(a=v_r(N)\) and write
\[
                N=H p^u r^a,\quad (H,p^u r)=1 .
\]
For odd \(r\) take \(p=2\), extracting the whole binary part. For \(r=2\) choose \(p=3,\ u=0\). Thus \(H\) is odd in both cases, and in the latter case the auxiliary prime need not be coprime to \(H\). The coprimality actually required is \((H,p^u r^a)=1\) and \(r\nmid H\).

Number the digits from zero, least significant first. Define \(C_k(v)=\#\{f\in F:f\equiv v\bmod r^{k+1}\}\). Call \(k\) selected if \(0\le k<a\) and
\[
 C_k(v)\equiv C_k(w)\pmod p\quad
       \text{whenever }v\equiv w\bmod r^k.
\]
Write \(J\) for the selected levels. The common complement is the set of residues whose base-\(r\) digits at positions \(a-1-k\) are zero for all \(k\in J\). All other positions are free. If a spectrum exists, \(|J|=e\). In fact every fixed pattern on the designated digits gives a valid complement.

### The size bound for \(J\)

Give each node of the residue tree the number of labelled descendants in \(F\). The root has mass \(r^e\), nonzero modulo \(p\). A node of mass nonzero modulo \(p\) has such a child. At a selected level, if one child is nonzero modulo \(p\), then all \(r\) children are. It follows by induction that at least \(r^{|J|}\) terminal nodes have positive mass. This proves \(r^{|J|}\le r^e\) without assuming any orthogonality.

### Every first difference forces a selected level

Set \(K=p^u r^a\). For a spectrum \(A\) of \(F\), apply the odd-factor projection theorem [odd_project](../Lean/FugledeDigitsOdd.lean) to delete \(H\). Its hypotheses hold since \(H\) is odd and coprime both to \(K\) and to the cardinality \(r^e\). The reduced lists remain a spectral pair. Orthogonality upon reduction can equivalently use the original column entries, because the root now has order \(K\).

Two rows cannot coincide modulo \(r^a\). Otherwise their orthogonality sum on the reduced list would be a vanishing sum of \(p\)-power roots of length \(r^e\), which is impossible. Indeed a trivial root gives the length itself, and a nontrivial \(p\)-power root forces divisibility of the length by \(p\) on evaluating its cyclotomic polynomial at one. This proves \(e\le a\), including when \(r\nmid N\).

For distinct rows \(x,y\), let \(s\) be their first differing \(r\)-digit. In the reduced group the character of their difference has order \(p^j r^{k+1}\), where \(k=a-1-s\) and \(0\le j\le u\). Thus the integral polynomial
\[
                  U(X)=\sum_{f\in F}X^f
\]
is divisible by \(\Phi_{p^j r^{k+1}}\). In characteristic \(p\) this gives \(\Phi_{r^{k+1}}\mid U\). For \(j>0\) the mixed cyclotomic polynomial reduces to the pure one raised to \(p^j-p^{j-1}\). For \(j=0\) no reduction of orders is needed.

Consequently \((X^{r^k}-1)U\) is a multiple of \(X^{r^{k+1}}-1\) over \(\mathbb F_p\). Summing its coefficients over each residue class of exponents modulo \(r^{k+1}\) gives zero. The counts \(C_k\) are therefore invariant modulo \(p\) under the shift by \(r^k\), so \(k\in J\).

### From the digit count to a direct sum

If two rows first differ at position \(s\), their translated negatives \(g-x,g-y\) still first differ at \(s\), since congruence modulo each \(r^\ell\mid N\) is translation invariant. The selected opposite digits of these translated rows define an injection
\[
       A\ \longrightarrow\ \{0,\ldots,r-1\}^{J}
\]
for **every** \(g\in\mathbb Z_N\). Since the codomain has at most \(r^e\) elements, the injection is bijective. Exactly one row gives the all-zero word for each \(g\). This is the direct sum asserted in Theorem 1. In particular the conclusion does not rely on treating deletion of internal digits as a homomorphism.

### Intersection with a window

Given \(g\), keep the row labels for which \(g-x\in L\). The character sum over \(S+F\) is a product, and the \(S\) factor does not vanish on differences within this slice. The rows in the slice are orthogonal on \(F\), hence at most \(r^e\) in number. Their average cardinality over all \(g\) is \(|S|r^e|L|/N=r^e\), so each slice has exactly \(r^e\) rows. Apply Theorem 1 to the slice and \(g\). There is a unique label with \(g-x\in L\cap M\). This proves Theorem 2.

## Prior results and scope

The reduction to a group with at most two prime factors is important for assessing priority. The odd-prime coordinate result of [Tan–Zhang, Lemma 2.2 and Theorem 2.3](https://arxiv.org/pdf/2610.02218) and the odd prime-power deletion in [Hexagon 2612.00680v2, §4.1](https://hexagonmath.org/pdf/2612.00680v2) precede this argument. The proof of [Malikiosis, Theorem 6.1](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/on-the-structure-of-spectral-and-tiling-subsets-of-cyclic-groups/C88B90F8C33116A63C5261E8B6289FBE) already uses both the reduction of mixed cyclotomic factors modulo the other prime and the injection by opposite digits. Applied with the fixed columns on the mask side, its cardinality equality and digit argument yield a common complement for the two-prime problem considered here. Combining this with whole odd-factor deletion and the quotient lift gives the mathematical substance of Theorem 1. We claim no priority for it. [Song–Wang](https://arxiv.org/abs/2611.38476) and [Fan–Kiss](https://arxiv.org/abs/2612.15147) treat the general two-prime group by broader methods. Only the prime-power-cardinality case of the two-prime setting is needed here.

The local sibling test above is convenient for computation and proof checking. Theorem 2 gives a way to use the common complement for mixed cardinalities without a shape hypothesis on the residual list. Priority for that factor theorem would require a separate investigation. In contrast, the prime-power **coindex** result cited in [Hexagon 2612.00680v2, §5.1](https://hexagonmath.org/pdf/2612.00680v2) concerns an assumption on the quotient of the modulus by the cardinality.

## Formal entry points

| File | Checked result |
|---|---|
| [FugledeThreeParity.lean](../Lean/FugledeThreeParity.lean) | The order of a ratio at the first differing digit, mixed-order reduction, the coefficient sums over residue classes, and preservation of the original column list after odd projection. |
| [FugledeWidthTree.lean](../Lean/FugledeWidthTree.lean) | The bound on the number of selected levels by induction on modular masses. |
| [FugledeThreeFree.lean](../Lean/FugledeThreeFree.lean) | The translated digit injection and bijection in the equality case. |
| [FugledeThreeUniversal.lean](../Lean/FugledeThreeUniversal.lean) | Factorization for every positive \(N\), the exponent bound, the sum bijection, the common complement for all labelled slices and the intersection theorem. |
| [FugledeWindow.lean](../Lean/FugledeWindow.lean) | The cancellation, dimension bound and saturation used in the intersection step. |

The two main declarations are `Fuglede.Three.prime_bijective` and `Fuglede.Three.prime_intersection`. They do not assume an unverified two-prime theorem or any of the papers cited here.


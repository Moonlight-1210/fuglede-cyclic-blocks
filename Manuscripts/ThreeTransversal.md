# A common complement when the omitted prime has arbitrary exponent

Let \(p,r,s\) be distinct primes with \(p<s\). Set
\[
 N=p^u r^{a+e}s,\qquad m=r^e s,\qquad a,e,u\ge0.
\]
Let \(F\) be a complete set of representatives modulo \(m\) in \(\mathbb Z_N\). Thus the \(p\)-coordinates and all the higher \(r\)-digits of the columns may depend arbitrarily on both of their low coordinates.

**Theorem.** Every spectrum \(A\) of every such \(F\) admits the same additive tiling complement
\[
 T=\{g\in\mathbb Z_N:g\bmod s=0,\quad g\bmod r^{a+e}<r^a\}.
\]
The theorem imposes no condition on the primitive-order Fourier coefficient of either set. In particular only one of those coefficients need vanish.

## Proof

Write \(\xi\) for a primitive \(N\)-th root. Index the columns by \(F(i,j)\equiv i\bmod r^e\), \(F(i,j)\equiv j\bmod s\). Fix \(g\in\mathbb Z_N\) and partition the rows \(x\in A\) according to the leading \(e\) digits in the \(r\)-coordinate of \(g-x\). Write \(S\) for one cell. Two members of \(S\) which agree modulo \(r^a\) agree modulo \(r^{a+e}\), by construction. If they also agree modulo \(s\), their orthogonality gives a vanishing sum of \(p\)-power roots of length \(m\), impossible since \(p\nmid m\).

If two members of \(S\) differ modulo \(r^a\), then the \(r\)-part of the order of their difference is strictly larger than \(r^e\). Their orthogonality survives restriction to the list \(B(j)=F(0,j)\). Indeed, multiplying the summands by any character of order dividing \(r^e\) leaves the order of the original character unchanged, and the conjugate sums vanish. Averaging these products selects precisely \(B\).

**A repeated residue forces a constant residue on the cell.** Suppose \(x\ne y\) in \(S\) agree modulo \(s\). Let \(k<a\) be their first different \(r\)-digit counting from zero. Put \(b=a+e-k\). The values \(B(j)\) must vary modulo \(r^b\). Otherwise the \(r\)-part of the restricted character is constant and, since the \(s\)-part is trivial, we would have a vanishing sum of \(p\)-power roots of length \(s\).

Now suppose \(z\in S\) has a different residue modulo \(s\). One of \(w=x,y\) differs from \(z\) modulo \(r^{k+1}\). The restricted sum for \(w,z\) has a nontrivial \(s\)-factor, so it reads
\[
 \sum_{j=0}^{s-1} D_j\,\omega^j=0
\]
for a primitive \(s\)-th root \(\omega\). Here \(D_j\) is the value at \(B(j)\) of the factor of order coprime to \(s\). All \(D_j\) are equal by conjugating \(\omega\) while fixing the other roots and applying Fourier inversion. Since that factor has order divisible by \(r^b\), the \(B(j)\) are constant modulo \(r^b\), a contradiction.

**The capacity is strict if repetition occurs.** In that case all members agree modulo \(s\), so any two distinct ones differ modulo \(r^a\). All their rows are pairwise orthogonal on \(B\). Subtract the common residue and divide the row indices by \(s\). This gives orthogonal rows at modulus \(p^u r^{a+e}\) with exactly \(s\) columns. The strict capacity lemma in [Three](Three.md) gives \(|S|<s\).

For clarity, if equality held, select the first varying \(p\)-digit of these divided rows. Some digit must vary, or a pure \(r\)-power sum of length \(s\) vanishes. Since \(p<s\), two rows agree through that digit, say through the first \(t\) digits. The columns then vary modulo \(p^{u-t}\), or again a pure \(r\)-power sum would vanish. Take a nonempty proper row class at digit \(t\) and a nonempty proper column class modulo \(p^{u-t}\). Orthogonality across that row cut survives restriction to the column class. In the normalized square matrix the coordinate projection on this row class therefore commutes with the projection on the span of those columns. Their product has integer trace equal to the product of the two class sizes divided by \(s\), contradicting primality.

Thus every cell has at most \(s\) members, with equality forcing each residue exactly once. There are \(r^e\) cells and \(r^e s\) rows, so every cell realizes equality. The simultaneous label of \(g-x\) consisting of its leading \(e\) digits and its residue modulo \(s\) runs through every possibility once. In particular it is zero exactly once. This is the representation \(g=x+t\) with \(t\in T\).

## Range and verification

The theorem complements [ThreeMixed](ThreeMixed.md), whose automatic condition at \(d=s\) is \(s<r\). Here the additional transversal hypothesis allows \(s>r\) even for an arbitrarily large omitted binary factor. For example take \(N=2^9 3^4 5\) and \(m=45\). A family with exactly one primitive-order zero is obtained by taking \(A=(N/m)\mathbb Z_N\) and any transversal \(F\) with nonzero primitive-order sum. The interval \([0,m)\) supplies one such \(F\) by the geometric series formula. This example illustrates the hypothesis. The proof concerns all spectra, including ones not given as subgroups.

[Uyar's prescribed-cardinality statement](https://aliuyar.dev/math/fuglede-cyclic-groups-pnm-lean4/) uses a bound on the binary part of the omitted factor. The listed cases of [Er1c0v0's project](https://github.com/Er1c0v0/fuglede-cyclic-lean) at size \(pqr\) or modulus \((pqr)^2\) do not cover this numerical example. Two-prime ambient groups already have general results, as noted in [ThreeMixed](ThreeMixed.md). No priority claim is made.

[FugledeThreeTransversal.lean](../Lean/FugledeThreeTransversal.lean) proves the result from the original cyclic row sums. The central declarations are `force_colour`, `transversal_cell` and `transversal_tiles`. The last declaration asserts bijectivity of addition on \(A\times T\).


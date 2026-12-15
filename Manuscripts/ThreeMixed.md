# Mixed cardinality and a saturated factor

Let \(p,r\) be distinct primes. Assume
\[
 N=H d p^u r^a,\qquad m=d r^e,\qquad d>0,\quad
 (d,pr)=1,\qquad H\text{ odd},\quad (H,d p^u r)=1.
\]
The integer \(d\) need not be prime or square-free. In the main application \(p=2\) and \(r,d\) are odd. For \(F\), any list of \(m\) columns, take the set \(J\) of levels \(0\le k<a\) such that all counts modulo \(r^{k+1}\) agree modulo \(p\) among every \(r\) siblings. This is the set computed from \(F\) in [ThreeUniversal](ThreeUniversal.md), with \(p\) the auxiliary prime.

**Theorem.** If \(|J|\le e\), every spectrum \(A\) of \(F\) admits the same additive tiling complement. One may take
\[
 M=\{g\in\mathbb Z_N:g\equiv0\bmod d,\quad
     \operatorname{digit}_{a-1-k}(g)=0\ \text{for all }k\in J\},
\]
where the digits are in base \(r\) and counted from zero. In particular the result holds **without any test on \(F\) when \(d<r\)**. The exponent \(u\) is unrestricted. If a spectrum exists under the stated criterion then \(|J|=e\).

**Proof.** Project away \(H\) using the odd-factor theorem. This preserves the original Fourier row sums at the reduced modulus, since reducing an integer exponent modulo the order of its root does not affect its value. Fix \(g\) and record on each translated row \(g-x\) the residue modulo \(d\) and all the stated digits.

Suppose two labels \(x,y\) have equal records. In particular \(x,y\) agree modulo \(d\), so write \(x=dx'+v,\ y=dy'+v\). Their ratio on any column is now the ratio for \(x',y'\) at modulus \(p^u r^a\). Equal residues modulo \(r^a\) would yield a vanishing \(p\)-power sum of length \(d r^e\), impossible since \(p\nmid d r^e\). The first differing \(r\)-digit \(s\) of \(x,y\) therefore exists. As \(d\) is a unit at \(r\), it is also the first differing \(r\)-digit of \(x',y'\). By mixed-order reduction modulo \(p\) as in [ThreeUniversal](ThreeUniversal.md), \(k=a-1-s\) is selected for \(F\). The digit at \(s\) must distinguish \(g-x\) from \(g-y\), a contradiction.

The \(d r^e\) rows thus inject into \(d r^{|J|}\) records for every \(g\). The hypothesis forces equality. Exactly one record is zero, proving the asserted tiling. Finally the tree count gives \(r^{|J|}\le d r^e\). If \(d<r\), the criterion follows immediately.

## Scope and verification

[Uyar's author statement](https://aliuyar.dev/math/fuglede-cyclic-groups-pnm-lean4/) for prescribed cardinality assumes that the binary part of the unused cofactor is smaller than the distinguished prime. For \(p=2\) this reads \(2^u<r\) in the notation here. Our automatic range uses \(d<r\), a condition on a different parameter. For example \(N=2^8\cdot3\cdot5^4\) and \(m=3\cdot5^2\) satisfy the present conditions even though \(2^8>5\). Cases with only two distinct primes in the modulus already have more general results, including [Song–Wang](https://arxiv.org/abs/2611.38476) and [Fan–Kiss](https://arxiv.org/abs/2612.15147). The reduction of cyclotomic factors and digit coding build on [Malikiosis, Theorem 6.1](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/on-the-structure-of-spectral-and-tiling-subsets-of-cyclic-groups/C88B90F8C33116A63C5261E8B6289FBE). The argument is independent of whether the two top-order coefficients vanish. No priority claim is made.

[FugledeThreeMixed.lean](../Lean/FugledeThreeMixed.lean) verifies the theorem from the original cyclic Fourier sums. `mixed_common` gives the checked-cardinality criterion. `mixed_small` gives the automatic case as a bijection of the Cartesian product onto the cyclic group.


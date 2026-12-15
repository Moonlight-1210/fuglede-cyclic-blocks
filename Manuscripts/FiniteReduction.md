# One modulus suffices for the CM tests at fixed cardinality

## The theorem

Fix \(m\ge 1\). For a nonempty labelled list \(A\) in \(\mathbb Z_N\) of length \(m\), write \(S_p(A,N)\) for the positive exponents \(j\) with \(p^j\mid N\) at which \(\sum_{x\in A}e(x/p^j)=0\), with \(e(t)=\exp(2\pi it)\). We ask for the following two conditions, denoted by CM.

1. Each \(S_p(A,N)\) contains \(v_p(m)\) distinct exponents.
2. For every nonempty finite set of distinct primes and every choice of \(j_p\in S_p(A,N)\), the sum \(\sum_{x\in A}\prod_p e(x/p^{j_p})\) is zero.

The first requirement gives equality of counts by divisibility of integer mask polynomials. The second checks one primitive character for the product order. Galois conjugacy gives all of them. In Lean the digit index is \(j-1\). See [Global.CM](../Lean/FugledeGlobal.lean), [quota_bound](../Lean/FugledeQuota.lean) and [CM.vanish](../Lean/FugledeBinaryCharacter.lean).

Let \(D(m)=\max\{d:d\mid m,\ d^2\le m\}\). Put
\[
 B_p=1+2\left\lfloor\frac{D(m)-1}{p-1}\right\rfloor,\quad
 b_2=B_2,\quad
 b_p=\min\left(B_p,\left\lfloor\frac{(m+p(p-1))v_p(m)}{p^2}\right\rfloor\right)\quad(p>2),
 \qquad M(m)=\prod_{p\mid 2m} p^{b_p}.
\]

**Single-modulus theorem.** The following statements are equivalent.

* For every \(N>0\), every \(m\)-element cyclic spectral set in \(\mathbb Z_N\) satisfies CM.
* Every \(m\)-element cyclic spectral set in \(\mathbb Z_{M(m)}\) satisfies CM.

Either statement implies that every cyclic spectral set of this cardinality tiles, with no restriction on the modulus. The Lean statements use the ordinary square character minor with mutually orthogonal labelled rows. The integers representing both sides may be taken in the standard interval. No divisibility \(m\mid N\) is assumed.

The exact entry points are [fixed_cardinality](../Lean/FugledeFixed.lean) and [finite_to_tiling](../Lean/FugledeFiniteTiling.lean). The equivalence concerns CM. We do not use the necessity of CM for tiles. A negative decision would give a spectral set failing CM. Interpreting that as a non-tile would require a separate argument.

## Proof

### Bounding the depth

Fix \(N=p^a w\), \(p\nmid w\). Where row and column prefix depths add to at most \(a\), the number of occupied classes on the two sides fits inside an integer rectangle of area \(m\). This follows by comparing the two smallest positive class sizes and the crossed divisibility of their product by \(m\).

For an odd prime, retain each position having positive common multiplicity in at least one of its parent blocks. Such a position forces both opposite widths to increase by at least \(p-1\). Count first the increases that end at width at most \(D(m)\), on either side. There are at most \(\lfloor(D(m)-1)/(p-1)\rfloor\) on each side. Two remaining positions would give a cut with both widths greater than \(D(m)\). This proves \(B_p\). At two, retain the positions at which both opposite trees branch. The same argument applies with increase one. The binary compression uses the four-entry phase ratio on every separated pair, without assuming the odd-prime rigidity theorem. See [Width](Width.md) and [Binary](Binary.md).

For odd \(p\) the determinant gives \(p\sum_g d_g\le m v_p(m)\), where \(g\) runs over every parent at every position. Positions with some \(p\nmid d_g\) number at most \(v_p(m)\) by the crossed congruences. All other retained positions cost at least \(p\) units each in \(\sum_g d_g\). This yields the other term in the minimum. In particular odd primes outside \(m\) disappear. The [block calculation](Blocks.md) and [valuation and selection proof](Digits.md) use the same \(d_g\).

### Descent with an adaptive test

If \(a>b_p\), take as transverse tests all products of characters of pure zero orders coming from primes different from \(p\), including the empty product. The one-choice argument in [Reflection](Reflection.md) selects a shortened row list that detects every failure of the required \(p\)-part. It remains spectral on \(p^n w\), \(n\le b_p\), with the row residues modulo \(w\) unchanged. The CRT calculation is in [BinaryCRT](../Lean/FugledeBinaryCRT.lean). All CM tests avoiding \(p\) are literally unchanged, and the remaining tests are exactly those covered by the selected weight family. This is the content of [Global.split](../Lean/FugledeGlobal.lean) and [Binary.trial](../Lean/FugledeBinaryBound.lean).

Consequently CM for this particular shorter spectrum implies CM for the initial list. The contrapositive takes any failure to a failure in a strictly smaller group. Strong induction yields a failure on a divisor of \(M(m)\), as in [finite_test](../Lean/FugledeFinite.lean). Different primes can be processed in succession. No commutativity of the compression operations for different primes is required.

### From a divisor to one modulus

To test at a multiple \(pN\), write \(N=p^a w\) and lift a spectral pair \(A,B\) to \(U,D\) by
\[
 U\equiv pA\bmod p^{a+1},\quad U\equiv A\bmod w,\qquad
 D\equiv B\bmod p^{a+1},\quad D\equiv pB\bmod w.
\]
Then \(U_iD_j\equiv pA_iB_j\bmod pN\), so the character matrix is identical. The new first pure \(p\)-order cannot vanish since every lifted row is divisible by \(p\). Every higher \(p\)-order is shifted by exactly one, including all mixed tests. The transverse conditions are unchanged. Hence CM on the lifted list gives CM on the original one. Iteration proves the assertion for every multiple. See [Embed](../Lean/FugledeEmbed.lean).

### Recovering an actual complement

Choose the required \(v_p(m)\) pure levels per prime. For each remaining order \(p^{k+1}\mid N\), include an independent digit \(0,\ldots,p-1\) of step \((N/p^{v_p(N)})p^k\). The resulting sum list \(C\) has \(m|C|=N\). At any nontrivial character, either all prime parts of its order are selected and the \(A\)-sum vanishes, or a missing part contributes a full geometric zero to the \(C\)-sum. Fourier inversion gives a bijective sum map. The proof in [Complement](../Lean/FugledeComplement.lean) and [Tiling](../Lean/FugledeTiling.lean) includes multiplicities, so distinctness does not need a separate assumption.

## Exact computation and its cost

[Exact.solve](../Lean/FugledeExact.lean) returns a Boolean. For positive \(m\), `solve_iff` identifies its true branch with the all-moduli CM statement, `solve_tiles` constructs a tiling in the sense of an existence proof, and `failure` gives the negative branch. Every test uses integer arithmetic. The implementation tests a primitive order \(d\) by reducing the integer mask times \(\prod_{p\mid d}(1-X^{d/p})\) modulo \(X^d-1\). At nonprimitive roots the multiplier vanishes. At primitive roots it is nonzero. See [Binary](Binary.md) for the proof. [Enumerate](../Lean/FugledeEnumerate.lean) restricts the tests to primes of \(m\) for the quotas and to subsets of the prime divisors of \(N\) with finitely many choices of levels for the mixed tests.

| \(m\) | \(M(m)\) | Full Boolean run |
| ---: | ---: | --- |
| 1 | 2 | true |
| 2 | 2 | true |
| 3 | 6 | true |
| 6 | 24 | not run |
| 30 | 1,036,800 | not run |
| 105 | 768,144,384,000 | not run |

The raw decision procedure ranges over \(M(m)^{2m}\) labelled pairs before short-circuiting. This is a finiteness result. Even at quite modest cardinality its direct implementation is impractical. The three small runs used Lean evaluation as smoke tests only. No theorem relies on evaluation of these runs.

## Scope

The stronger target that all cyclic spectral sets satisfy CM remains open here. There is no argument here bounding the cardinality of a potential counterexample independently of the modulus. A one-dimensional real-line claim would also need the relevant reductions outside finite cyclic groups. Compare the [literature audit](Literature.md) for earlier forms of digit reduction, rank formulas, and the recently covered families. No priority claim is made for the existence of a finite test or its bound.

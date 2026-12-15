# Multiplying Fourier masks and intersecting complements

Write \(e_N(t)=\exp(2\pi it/N)\) and \(\widehat S(x)=\sum_{s\in S}e_N(xs)\), using multiplicities. Say a window \(L\subset\mathbb Z_N\) is admissible for a nonempty list \(S\) when
\[
 |L||S|=N,\qquad \widehat S(x)\ne0\quad(x\in L-L).
\]
For \(S\) alone this is the familiar difference-set packing test. In particular the geometry of a box and its dual box has been studied in [Spectra for cubes in products of finite cyclic groups](https://arxiv.org/abs/1602.03165). Here we need the case of a factor of a spectrum. There is no requirement that the second factor admit this difference-set test.

## Factor theorem

Let \(B\) be the list of all pairwise sums \(s+f\) with \(s\in S,\ f\in F\), \(F\ne\varnothing\). Let \(A\) be any list of length \(|S||F|\) whose distinct labelled rows are orthogonal on \(B\). If \(L\) is admissible for \(S\), then for **every** \(g\in\mathbb Z_N\) the labelled slice
\[
 A_g=\{a\in A:g-a\in L\}
\]
has length \(|F|\) and is a spectrum for \(F\). Consequently if a single set \(M\) tiles every spectrum of \(F\), then **\(L\cap M\) tiles every spectrum of \(B\)**. For a particular \(A\) it suffices to know the tiling assertion for the spectra of \(F\) contained in \(A\).

Indeed, for distinct labels of the slice, \(0=\widehat B(a-a')=\widehat S(a-a')\widehat F(a-a')\). Cancel the nonzero factor. The resulting orthogonal rows give \(|A_g|\le |F|\). Counting \((g,a)\) gives \(\sum_g |A_g|=|L||A|=N|F|\), so equality holds at every translate. Now exactly one label of \(A_g\) has \(g-a\in M\). This is the requisite uniqueness in \(A+(L\cap M)\). See [Window](../Lean/FugledeWindow.lean), `saturated` and `intersection`.

The same argument works with each translate of \(L\). When \(B\) is spectral this forces \(|(L+t)\cap M|=N/|B|\) for every \(t\). A factor which has a spectrum but no admissible window may still be used as the final factor \(F\) when its spectra have a common tiling complement.

## A prime-power residual factor

Suppose \(N=H2^u r^{c+e}\), \(r\) prime, \(H\) odd, \((H,2^u r^{c+e})=1\), and \(u=0\) or \(2\nmid r^e\). Let \(F=(f_i)_{0\le i<r^e}\) have \(f_i\equiv i\pmod{r^e}\). For each \(t<r^e\) define
\[
 M_t=\{z\in\mathbb Z_N:\lfloor z/r^c\rfloor\equiv t\pmod{r^e}\}.
\]
For every \(S,L\) as above and every spectrum \(A\) of \(S+F\), one has
\(A\oplus (L\cap M_t)=\mathbb Z_N\).
The number of prime factors of \(H\) is unrestricted. This is [WindowPower](../Lean/FugledeWindowPower.lean), `power_intersection`.

To see why \(M_t\) works, apply the crossed projection identity to a full spectrum of \(F\) at the cut corresponding to \(r^c\) and \(r^e\). Each residue of \(F\bmod r^e\) occurs once, so the size of each occupied row class modulo \(r^c\) is divisible by \(r^e\). There is just one such class. Remove the odd factor \(H\) by [odd_project](../Lean/FugledeDigitsOdd.lean). Two different rows agreeing modulo \(r^{c+e}\) would now give a zero sum of \(r^e\) roots of unity of order dividing \(2^u\). For \(u=0\) this is impossible and otherwise the length is odd. Thus the top \(e\) digits of all translated differences are distinct, hence exhaustive. See [power_capacity](../Lean/FugledeThreePower.lean).

The hypotheses concern a factorization of the column list. No factorization of arbitrary cyclic spectra is asserted. Even for a general three-prime transversal the translated rectangles of [Three](Three.md) are an additional restriction.

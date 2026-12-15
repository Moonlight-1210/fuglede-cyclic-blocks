import FugledeDigits
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Fuglede.Digits
open Matrix Finset
open scoped ComplexConjugate ComplexOrder
variable {I J G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype G]

omit [DecidableEq I] in
private theorem equality_log (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hp : ∏ i, x i = 1) (hs : ∑ i, x i = (Fintype.card I:ℝ)) :
    ∀ i, x i = 1 := by
  have hpos (i : I) : 0 < x i := lt_of_le_of_ne (hx i)
    (Ne.symm ((prod_ne_zero_iff.mp (hp ▸ one_ne_zero : ∏ i, x i ≠ 0)) i (mem_univ i)))
  have he : ∑ i, Real.log (x i) = ∑ i, (x i - 1) := by
    rw [← Real.log_prod (fun i _ => (hpos i).ne'), hp, Real.log_one,
      sum_sub_distrib, hs, sum_const, card_univ, nsmul_eq_mul, mul_one, sub_self]
  intro i
  by_contra hi
  exact (Real.log_lt_sub_one_of_pos (hpos i) hi).ne
    ((sum_eq_sum_iff_of_le (fun j _ => Real.log_le_sub_one_of_pos (hpos j))).mp he i (mem_univ i))

/-- Equality in the trace-determinant inequality forces a scalar matrix. -/
theorem scalar_of_trace_det (T : Matrix I I ℂ) (hT : T.PosSemidef)
    (m : ℕ) (hm : m ≠ 0) (hI : Fintype.card I = m)
    (ht : T.trace = (m:ℂ)*m) (hd : T.det = (m:ℂ)^m) :
    T = (m:ℂ) • (1 : Matrix I I ℂ) := by
  let x := hT.isHermitian.eigenvalues
  have hs : ∑ i, x i = (m:ℝ)*m := by
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, ← ht,
      hT.isHermitian.trace_eq_sum_eigenvalues]
    rfl
  have hp : ∏ i, x i = (m:ℝ)^m := by
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_natCast, ← hd,
      hT.isHermitian.det_eq_prod_eigenvalues]
    rfl
  have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have he : ∀ i, x i / m = 1 := by
    apply equality_log
    · exact fun i => div_nonneg (hT.eigenvalues_nonneg i) (Nat.cast_nonneg _)
    · rw [prod_div_distrib, hp, prod_const, card_univ, hI, div_self (pow_ne_zero _ hm')]
    · rw [← sum_div, hs, hI, mul_div_cancel_right₀ _ hm']
  have hDiag : diagonal (RCLike.ofReal ∘ hT.isHermitian.eigenvalues) =
      (m:ℂ) • (1 : Matrix I I ℂ) := by
    rw [smul_one_eq_diagonal]
    congr 1
    funext i
    change (x i:ℂ) = _
    rw [(div_eq_one_iff_eq hm').mp (he i), Complex.ofReal_natCast]
  rw [hT.isHermitian.spectral_theorem, hDiag, map_smul, map_one]

def Flat (A : Matrix I I ℂ) : Prop := ∀ i j, A i j * conj (A i j) = 1

/-- Equality in the complex Hadamard determinant bound, in the flat case. -/
theorem flat_of_det (A : Matrix I I ℂ) (m : ℕ) (hm : m ≠ 0) (hI : Fintype.card I = m)
    (ha : Flat A) (hd : A.det * conj A.det = (m:ℂ)^m) :
    A * Aᴴ = (m:ℂ) • (1 : Matrix I I ℂ) := by
  apply scalar_of_trace_det _ (posSemidef_self_mul_conjTranspose A) m hm hI
  · unfold Flat at ha
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.star_def, ha, sum_const, card_univ, nsmul_eq_mul, mul_one, hI]
  · rw [det_mul, det_conjTranspose]
    exact hd

#print axioms scalar_of_trace_det
#print axioms flat_of_det

/-- Each entry has a path through a finite set of parents, with one child
pair at each visited parent. The coefficient matrix is dephased. -/
structure Paths (I J G : Type*) where
  A : Matrix I I ℂ
  visit : I → I → Finset G
  edge : I → I → G → J × J

def Paths.mask (B : Paths I J G) (Z : G → Matrix J J ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => B.A i j * ∏ g ∈ B.visit i j,
    Z g (B.edge i j g).1 (B.edge i j g).2

def residual (r : G → J → J → ℕ) (Z : G → Matrix J J ℂ) : ℂ :=
  ∏ g, ∏ i, ∏ j, (Z g i j) ^ (r g i j)

/-- Exact determinant shape as a pointwise complex identity. -/
def Shape (B : Paths I J G) (c : ℂ) (d : G → ℕ) (r : G → J → J → ℕ) : Prop :=
  ∀ Z : G → Matrix J J ℂ, (B.mask Z).det =
    c * (∏ g, (Z g).det ^ d g) * residual r Z

private theorem sq_prod {T : Type*} (s : Finset T) (f : T → ℂ) :
    (∏ i ∈ s, f i) * conj (∏ i ∈ s, f i) = ∏ i ∈ s, (f i * conj (f i)) := by
  rw [map_prod, prod_mul_distrib]

private theorem sq_pow (z : ℂ) (n : ℕ) :
    z^n * conj (z^n) = (z * conj z)^n := by rw [map_pow, mul_pow]

omit [DecidableEq J] in
theorem residual_unit (r : G → J → J → ℕ) (Z : G → Matrix J J ℂ)
    (hz : ∀ g, Flat (Z g)) :
    residual r Z * conj (residual r Z) = 1 := by
  unfold Flat at hz
  simp only [residual, sq_prod, sq_pow, hz, one_pow, prod_const_one]

omit [Fintype J] [DecidableEq J] [Fintype G] [DecidableEq I] [Fintype I] in
theorem Paths.flat (B : Paths I J G) (Z : G → Matrix J J ℂ) (ha : Flat B.A)
    (hz : ∀ g, Flat (Z g)) : Flat (B.mask Z) := by
  intro i j
  unfold Flat at hz
  simp only [Paths.mask, of_apply, map_mul]
  rw [mul_mul_mul_comm, ha i j, one_mul, sq_prod]
  simp only [hz, prod_const_one]

theorem Shape.valuation {B : Paths I J G} {c : ℂ} {d : G → ℕ} {r : G → J → J → ℕ}
    (hs : Shape B c d r) (H : Matrix J J ℂ) (m p : ℕ)
    (hp : p.Prime) (hm : m ≠ 0)
    (hI : Fintype.card I = m) (hJ : Fintype.card J = p)
    (hA : ∀ i j, IsIntegral ℤ (B.A i j))
    (hU : B.mask (fun _ => H) * (B.mask (fun _ => H))ᴴ = (m:ℂ) • (1 : Matrix I I ℂ))
    (hH : H * Hᴴ = (p:ℂ) • (1 : Matrix J J ℂ)) (hflat : Flat H) :
    IsIntegral ℤ c ∧ p^(p*∑ g, d g) ∣ m^m ∧ p*(∑ g, d g) ≤ m*m.factorization p := by
  let n (i j : I) := ∑ g ∈ B.visit i j, if (B.edge i j g).1 = (B.edge i j g).2 then 0 else 1
  let S := ∑ g, ∑ i, ∑ j, if i = j then 0 else r g i j
  apply valuation_from_masks B.A _ H n c _ _ S m p hp hm hI hJ hA hU hH
    (residual_unit r _ (fun _ => hflat))
  · intro t
    have he : Matrix.of (fun i j => B.A i j * t ^ n i j) =
        B.mask (fun _ => pencil J t) := by
      ext i j
      simp only [Paths.mask, Matrix.of_apply, n, ← prod_pow_eq_pow_sum, pencil]
      congr 1
      apply prod_congr rfl
      intro g _
      split <;> simp
    have hw : residual r (fun _ => pencil J t) = t^S := by
      simp only [residual, S, ← prod_pow_eq_pow_sum, pencil, Matrix.of_apply]
      apply prod_congr rfl
      intro g _
      apply prod_congr rfl
      intro i _
      apply prod_congr rfl
      intro j _
      split <;> simp
    rw [he, hs, prod_pow_eq_pow_sum, hw]
  · rw [hs, prod_pow_eq_pow_sum]

#print axioms Shape.valuation
private theorem norm_shape {B : Paths I J G} {c : ℂ} {d : G → ℕ} {r : G → J → J → ℕ}
    (hs : Shape B c d r) (Z : G → Matrix J J ℂ) (hz : ∀ g, Flat (Z g)) :
    (B.mask Z).det * conj (B.mask Z).det =
    (c * conj c) * ∏ g, ((Z g).det * conj (Z g).det) ^ d g := by
  rw [hs, map_mul, mul_mul_mul_comm, residual_unit r Z hz, mul_one, map_mul,
    mul_mul_mul_comm, sq_prod]
  simp only [sq_pow]

/-- It suffices to preserve the squared determinant at every coupled parent.
The new masks can be chosen jointly, even on nested paths. -/
theorem Shape.replace {B : Paths I J G} {c : ℂ} {d : G → ℕ} {r : G → J → J → ℕ}
    (hs : Shape B c d r) (H Z : G → Matrix J J ℂ)
    (hm : Fintype.card I ≠ 0)
    (hA : Flat B.A) (hH : ∀ g, Flat (H g)) (hZ : ∀ g, Flat (Z g))
    (hU : B.mask H * (B.mask H)ᴴ =
      (Fintype.card I:ℂ) • (1 : Matrix I I ℂ))
    (hnorm : ∀ g, d g ≠ 0 →
      (Z g).det * conj (Z g).det = (H g).det * conj (H g).det) :
    B.mask Z * (B.mask Z)ᴴ = (Fintype.card I:ℂ) • (1 : Matrix I I ℂ) := by
  apply flat_of_det _ _ hm rfl (B.flat Z hA hZ)
  rw [← norm_det _ _ rfl hU, norm_shape hs H hH, norm_shape hs Z hZ]
  congr 1
  apply prod_congr rfl
  intro g _
  by_cases hg : d g = 0
  · simp [hg]
  rw [hnorm g hg]

/-- Exact simultaneous deletion criterion at the matrix level. Deleted
parents may have arbitrary singular flat masks. All retained masks are
Hadamard. In the obstructed case the new matrix is singular. -/
theorem Shape.deletion_iff {B : Paths I J G} {c : ℂ} {d : G → ℕ} {r : G → J → J → ℕ}
    (hs : Shape B c d r) (H Z : G → Matrix J J ℂ) (drop : G → Prop)
    (hm : Fintype.card I ≠ 0)
    (hA : Flat B.A) (hH : ∀ g, Flat (H g)) (hZ : ∀ g, Flat (Z g))
    (hU : B.mask H * (B.mask H)ᴴ = (Fintype.card I:ℂ) • (1 : Matrix I I ℂ))
    (ho : ∀ g, H g * (H g)ᴴ = (Fintype.card J:ℂ) • (1 : Matrix J J ℂ))
    (hkeep : ∀ g, ¬ drop g → Z g * (Z g)ᴴ =
      (Fintype.card J:ℂ) • (1 : Matrix J J ℂ))
    (hdrop : ∀ g, drop g → (Z g).det = 0) :
    (B.mask Z * (B.mask Z)ᴴ = (Fintype.card I:ℂ) • (1 : Matrix I I ℂ) ↔
      ∀ g, drop g → d g = 0) ∧
    ((B.mask Z).det ≠ 0 ↔ ∀ g, drop g → d g = 0) := by
  have hor : (∀ g, drop g → d g = 0) →
      B.mask Z * (B.mask Z)ᴴ = (Fintype.card I:ℂ) • (1 : Matrix I I ℂ) := by
    intro he
    apply hs.replace H Z hm hA hH hZ hU
    intro g hg
    rw [norm_det _ _ rfl (ho g), norm_det _ _ rfl (hkeep g (fun h => hg (he g h)))]
  have hne : B.mask Z * (B.mask Z)ᴴ = (Fintype.card I:ℂ) • (1 : Matrix I I ℂ) →
      (B.mask Z).det ≠ 0 := by
    intro h hz
    have hdet := norm_det _ _ rfl h
    rw [hz, zero_mul] at hdet
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hm) hdet.symm
  have hd : (B.mask Z).det ≠ 0 → ∀ g, drop g → d g = 0 := by
    intro h g hg
    by_contra hne'
    apply h
    rw [hs, prod_eq_zero (mem_univ g) (by rw [hdrop g hg,zero_pow hne']), mul_zero, zero_mul]
  exact ⟨⟨fun h => hd (hne h), hor⟩, ⟨hd, fun h => hne (hor h)⟩⟩

#print axioms Shape.replace
#print axioms Shape.deletion_iff
end Fuglede.Digits


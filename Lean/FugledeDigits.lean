import FugledeRank
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Algebra.Rat
import FugledePath
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.Polynomial.Roots

/-!
A univariate specialization extracts the extremal coefficient simultaneously
for all parents.  The determinant identity need only hold pointwise over ℂ.
-/

namespace Fuglede.Digits
open Polynomial Matrix Finset
open scoped ComplexConjugate

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The same parameter is used on every off-diagonal entry. -/
def pencil (J : Type*) [DecidableEq J] (t : ℂ) : Matrix J J ℂ :=
  Matrix.of fun i j => if i = j then 1 else t

private theorem pencil_poly (J : Type*) [DecidableEq J] [Fintype J] :
    ∃ q : ℂ[X], (∀ t : ℂ, q.eval t = (pencil J t).det) ∧ q.eval 0 = 1 := by
  let P : Matrix J J ℂ[X] := Matrix.of fun i j => if i = j then 1 else X
  have he (t : ℂ) : P.det.eval t = (pencil J t).det := by
    change (evalRingHom t) P.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [P, pencil, hij]
  refine ⟨P.det, he, ?_⟩
  have h0 : pencil J 0 = 1 := by ext i j; simp [pencil, Matrix.one_apply]
  rw [he, h0, det_one]

/-- Univariate coefficient extraction for a matrix of weighted monomials.
No polynomial identity is required as input, only complex evaluations. -/
theorem extremal_integral (J : Type*) [DecidableEq J] [Fintype J]
    (A : Matrix I I ℂ) (n : I → I → ℕ) (c : ℂ) (D S : ℕ)
    (hA : ∀ i j, IsIntegral ℤ (A i j))
    (he : ∀ t : ℂ, (Matrix.of (fun i j => A i j * t ^ n i j)).det =
      c * (pencil J t).det ^ D * t ^ S) :
    IsIntegral ℤ c := by
  let R := integralClosure ℤ ℂ
  let f : R →+* ℂ := R.val.toRingHom
  let B : Matrix I I R := Matrix.of fun i j =>
    ⟨A i j, (mem_integralClosure_iff ℤ ℂ).mpr (hA i j)⟩
  let M : Matrix I I (Polynomial R) := Matrix.of fun i j => C (B i j) * X ^ n i j
  obtain ⟨q,hq,h0⟩ := pencil_poly J
  have hpoly : M.det.map f = C c * q ^ D * X ^ S := by
    apply Polynomial.funext
    intro t
    rw [eval_mul, eval_mul, eval_C, eval_pow, hq, eval_pow, eval_X, ← he]
    change (evalRingHom t) ((mapRingHom f) M.det) = _
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    simp [M, f, B]
  have hc : f (M.det.coeff S) = c := by
    rw [← coeff_map, hpoly]
    have h := coeff_mul_X_pow (C c * q ^ D) S 0
    rw [zero_add, coeff_zero_eq_eval_zero, eval_mul, eval_C, eval_pow, h0, one_pow, mul_one] at h
    exact h
  rw [← hc]
  exact (mem_integralClosure_iff ℤ ℂ).mp (M.det.coeff S).property

/-- An integral complex quotient of natural numbers is an integer. -/
theorem divides_of_integral_quotient {x y : ℕ} (hy : y ≠ 0) {u : ℂ}
    (hu : IsIntegral ℤ u) (he : (x:ℂ) = y * u) :
    y ∣ x := by
  let q := (x:ℚ) / y
  have hq : algebraMap ℚ ℂ q = u := by
    have hy' : (y:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hy
    rw [show q = (x:ℚ) / y from rfl, map_div₀, map_natCast, map_natCast, he]
    field_simp
  have hq' : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ ℂ)).mp (hq.symm ▸ hu)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq'
  have hz' : (x:ℚ) = y * z := by
    have hy' : (y:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy
    change (z:ℚ) = q at hz
    rw [hz]
    unfold q
    field_simp
  exact Int.natCast_dvd_natCast.mp ⟨z, by exact_mod_cast hz'⟩

theorem norm_det (U : Matrix I I ℂ) (m : ℕ) (hcard : Fintype.card I = m)
    (h : U * Uᴴ = (m:ℂ) • (1 : Matrix I I ℂ)) :
    U.det * conj U.det = (m:ℂ)^m := by
  have he := congrArg Matrix.det h
  rw [det_mul, det_conjTranspose, det_smul, det_one, mul_one, hcard] at he
  exact he

/-- Exact divisibility and total valuation from two specializations of
the complex mask formula. Here A contains the dephased entries, H is the
common Fourier mask, U is the original matrix and w the residual phase. -/
theorem valuation_from_masks
    (A U : Matrix I I ℂ) (H : Matrix J J ℂ)
    (n : I → I → ℕ) (c w : ℂ) (D S m p : ℕ)
    (hp : p.Prime) (hm : m ≠ 0)
    (hI : Fintype.card I = m) (hJ : Fintype.card J = p)
    (hA : ∀ i j, IsIntegral ℤ (A i j))
    (hU : U * Uᴴ = (m:ℂ) • (1 : Matrix I I ℂ))
    (hH : H * Hᴴ = (p:ℂ) • (1 : Matrix J J ℂ))
    (hw : w * conj w = 1)
    (he : ∀ t : ℂ, (Matrix.of (fun i j => A i j * t ^ n i j)).det =
      c * (pencil J t).det ^ D * t ^ S)
    (hu : U.det = c * H.det ^ D * w) :
    IsIntegral ℤ c ∧ p^(p*D) ∣ m^m ∧ p*D ≤ m*m.factorization p := by
  have hc := extremal_integral J A n c D S hA he
  have hconj : IsIntegral ℤ (conj c) :=
    IsIntegral.map (starRingEnd ℂ).toIntAlgHom hc
  have hnorm : ((m^m : ℕ):ℂ) = ((p^(p*D) : ℕ):ℂ) * (c * conj c) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← norm_det U m hI hU, hu, map_mul, map_mul,
      map_pow, pow_mul, ← norm_det H p hJ hH, mul_pow]
    calc
      _ = (H.det ^ D * conj H.det ^ D) * (c * conj c) * (w * conj w) := by ring
      _ = _ := by rw [hw, mul_one]
  have hd := divides_of_integral_quotient (pow_ne_zero _ hp.ne_zero) (hc.mul hconj) hnorm
  obtain ⟨z,hz⟩ := hd
  exact ⟨hc, ⟨z,hz⟩, valuation_bound hp hm hz⟩

#print axioms extremal_integral
#print axioms valuation_from_masks

end Fuglede.Digits


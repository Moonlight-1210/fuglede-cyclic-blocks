import FugledeBlocksForm
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Determinants of matrix units with multiplicity

We give algebraic finite-dimensional determinant formulas using the
rectangular determinant identity. The frames may have nontrivial kernels.
No choice of compatible orthonormal bases across parents is needed.
-/

open Finset
open scoped Kronecker
namespace Fuglede.Blocks

variable {I X K : Type*} [Fintype I] [Fintype X] [DecidableEq X] [Field K]

/-- Dimension of the image of a matrix. -/
noncomputable def dim (Q : Matrix X X K) : ℕ :=
  Module.finrank K (LinearMap.range Q.toLin')

/-- A factorization of an idempotent through its image. -/
theorem retract (Q : Matrix X X K) (hq : Q * Q = Q) :
    ∃ Y : Matrix X (Fin (dim Q)) K, ∃ Z : Matrix (Fin (dim Q)) X K, Y * Z = Q ∧ Z * Y = 1 := by
  let f := Q.toLin'
  let b : Module.Basis (Fin (dim Q)) K (LinearMap.range f) := Module.finBasis K (LinearMap.range f)
  let e := Pi.basisFun K X
  let g := (LinearMap.range f).subtype
  let h := f.rangeRestrict
  have hf : f.comp f = f := by
    unfold f
    rw [← Matrix.toLin'_mul, hq]
  have hgh : g.comp h = f := rfl
  have hhg : h.comp g = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    exact LinearMap.congr_fun hf x
  refine ⟨LinearMap.toMatrix b e g, LinearMap.toMatrix e b h, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, hgh]
    unfold e f
    rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix_comp, hhg, LinearMap.toMatrix_id]

theorem dim_trace (Q : Matrix X X K) (hq : Q * Q = Q) :
    Q.trace = (dim Q : K) := by
  obtain ⟨Y,Z,hy,hz⟩ := retract Q hq
  calc
    _ = (Y * Z).trace := congrArg Matrix.trace hy.symm
    _ = _ := by rw [Matrix.trace_mul_comm, hz, Matrix.trace_one, Fintype.card_fin]

theorem det_scale (E : Matrix X X K) (he : E * E = E) (z : K) :
    (1 + (z-1) • E).det = z ^ dim E := by
  obtain ⟨Y,Z,hy,hz⟩ := retract E he
  have h : (1 : Matrix (Fin (dim E)) (Fin (dim E)) K) + (z-1) • 1 = z • 1 := by
    rw [sub_smul, one_smul, add_sub_cancel]
  calc
    _ = (1 + ((z-1) • Y) * Z).det := by rw [Matrix.smul_mul, hy]
    _ = _ := by
      rw [Matrix.det_one_add_mul_comm, Matrix.mul_smul, hz, h, Matrix.det_smul, Matrix.det_one,
        Fintype.card_fin, mul_one]

/-- Independent variables on disjoint summands, leaving the rest untouched. -/
theorem det_scales {J : Type*} (E : J → Matrix X X K)
    (he : ∀ j, E j * E j = E j) (ho : ∀ j k, j ≠ k → E j * E k = 0)
    (z : J → K) (s : Finset J) :
    (1 + ∑ j ∈ s, (z j - 1) • E j).det = ∏ j ∈ s, z j ^ dim (E j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    let T := ∑ k ∈ s, (z k - 1) • E k
    have h : E j * T = 0 := by
      rw [show T = ∑ k ∈ s, (z k - 1) • E k from rfl, mul_sum]
      apply sum_eq_zero
      intro k hk
      rw [mul_smul_comm, ho j k (fun heq => hj (heq.symm ▸ hk)), smul_zero]
    rw [sum_insert hj, prod_insert hj, ← ih, ← det_scale _ (he j), ← Matrix.det_mul]
    change (1 + ((z j - 1) • E j + T)).det = ((1 + (z j - 1) • E j) * (1 + T)).det
    rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, h, smul_zero, add_zero]
    congr 1
    abel

section
variable [DecidableEq I]

/-- Coupled variables on a family of matrix units. This formula uses only
a retraction and the frame relations, and applies to arbitrary fields. -/
theorem det_units (Q : Matrix X X K) (L D : I → Matrix X X K)
    (hq : Q * Q = Q)
    (hs : ∀ i, L i * Q = L i)
    (hi : ∀ i, D i * L i = Q)
    (ho : ∀ i j, i ≠ j → D i * L j = 0)
    (A : Matrix I I K) :
    (1 + ∑ i, ∑ j, (A - 1) i j • (L i * D j)).det = A.det ^ dim Q := by
  obtain ⟨Y,Z,hy,hz⟩ := retract Q hq
  let B : Matrix X (I × Fin (dim Q)) K := Matrix.of fun x v => (L v.1 * Y) x v.2
  let C : Matrix (I × Fin (dim Q)) X K :=
    Matrix.of fun u x => ∑ j, (A-1) u.1 j * (Z * D j) u.2 x
  have hbc : B * C = ∑ i, ∑ j, (A-1) i j • (L i * D j) := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    apply Fintype.sum_congr
    intro i
    simp only [B, C, Matrix.of_apply, mul_sum]
    rw [sum_comm, Matrix.sum_apply]
    apply Fintype.sum_congr
    intro j
    have ht : (L i * Y) * (Z * D j) = L i * D j := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (L i) Y, hy, hs]
    rw [Matrix.smul_apply, smul_eq_mul, ← ht, Matrix.mul_apply, mul_sum]
    apply Fintype.sum_congr
    intro k
    ring
  have hcb : 1 + C * B = A ⊗ₖ (1 : Matrix (Fin (dim Q)) (Fin (dim Q)) K) := by
    ext ⟨i,r⟩ ⟨k,s⟩
    have h : (C * B) (i,r) (k,s) = (A-1) i k *
        (1 : Matrix (Fin (dim Q)) (Fin (dim Q)) K) r s := by
      rw [Matrix.mul_apply]
      simp only [C, B, Matrix.of_apply, sum_mul]
      rw [sum_comm]
      have hs' : ∀ j, (∑ x, (A-1) i j * (Z * D j) r x * (L k * Y) x s) =
          (A-1) i j * (Z * (D j * L k) * Y) r s := by
        intro j
        rw [← Matrix.mul_assoc Z, Matrix.mul_assoc (Z * D j), Matrix.mul_apply, mul_sum]
        simp only [mul_assoc]
      simp only [hs']
      rw [Fintype.sum_eq_single k]
      · rw [hi, show Z * Q * Y = 1 from by
          calc
            _ = Z * (Y * Z) * Y := by rw [hy]
            _ = _ := by rw [← Matrix.mul_assoc, hz, Matrix.one_mul, hz]]
      · intro j hj
        rw [ho _ _ hj, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, mul_zero]
    rw [Matrix.add_apply, h, Matrix.kronecker_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.one_apply, Matrix.one_apply]
    by_cases hik : i = k <;> by_cases hrs : r = s <;> simp [hik, hrs]
  rw [← hbc, Matrix.det_one_add_mul_comm, hcb, Matrix.det_kronecker, Fintype.card_fin,
    Matrix.det_one, one_pow, mul_one]

end

#print axioms det_units
#print axioms det_scales

end Fuglede.Blocks



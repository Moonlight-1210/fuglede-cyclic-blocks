import FugledeBinary

/-!
# A local test for commutation

Reflecting a single rectangular block preserves the Gram matrix precisely
when the corresponding row and transported column projections commute.
The algebraic identity needs neither dimension nor invertibility.
-/
namespace Fuglede.Binary
open Matrix Finset Fuglede.Digits Fuglede.Blocks Fuglede.Cyclic

section
variable {R : Type*} [Ring R]

def reflect (P E U : R) : R := U - P*U*E - P*U*E

theorem reflect_eq [Algebra ℂ R] {P E : R} (hp : P*P = P) (he : E*E = E)
    (U V : R) : reflect P E U * reflect E P V = U*V ↔ P*(U*E*V) = (U*E*V)*P := by
  let Q := U*E*V
  let T := P*Q + Q*P - P*Q*P - P*Q*P
  have h : reflect P E U * reflect E P V = U*V - (T+T) := by
    unfold reflect T Q
    simp only [sub_mul,mul_sub,mul_assoc]
    rw [← mul_assoc E E,he]
    noncomm_ring
  rw [h,sub_eq_self]
  change T+T = 0 ↔ P*Q = Q*P
  constructor
  · intro hT
    have ht : T = 0 := by
      rw [← two_smul ℂ] at hT
      exact (smul_eq_zero.mp hT).resolve_left (by norm_num)
    apply sub_eq_zero.mp
    have ht' : T*(1-P-P) = P*Q-Q*P := by
      unfold T
      simp only [add_mul,sub_mul,mul_sub,mul_assoc,hp]
      noncomm_ring
    rw [← ht',ht,zero_mul]
  · intro hc
    have hq : P*Q*P = Q*P := by rw [hc,mul_assoc,hp]
    unfold T
    rw [hq,hc]
    noncomm_ring

theorem reflect_star [StarRing R] [Algebra ℂ R] {P E : R}
    (hp : P*P = P) (he : E*E = E) (hp' : star P = P) (he' : star E = E) (U : R) :
    reflect P E U * star (reflect P E U) = U * star U ↔
      P*(U*E*star U) = (U*E*star U)*P := by
  have hs : star (reflect P E U) = reflect E P (star U) := by
    simp only [reflect,star_sub,star_mul,hp',he',mul_assoc]
  rw [hs,reflect_eq hp he]

end

variable {X : Type*} [Fintype X] [DecidableEq X] {p a N : ℕ} {ζ : ℂ} {A B : X → ℕ}

theorem flip_iff (hn : 0 < N) (hz : IsPrimitiveRoot ζ N) (hr : rows ζ A B)
    (hm : Fintype.card X ≠ 0) (d u e v : ℕ) :
    Orth (reflect (axis A d u) (axis B e v) (fourier ζ A B)) ↔
      axis A d u * dualAxis ζ A B e v = dualAxis ζ A B e v * axis A d u := by
  have hm' : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hu : fourier ζ A B * star (fourier ζ A B) =
      (Fintype.card X : ℂ) • (1 : Matrix X X ℂ) := by
    have h := mul_eq_one_comm.mp (inverses hn hz hr (Equiv.refl X) hm)
    rw [back_star hn hz,Matrix.mul_smul] at h
    rw [← h,smul_inv_smul₀ hm']
  unfold Orth
  rw [← Matrix.star_eq_conjTranspose,← hu,
    reflect_star (axis_idem ..) (axis_idem ..) (axis_star ..) (axis_star ..)]
  rw [dualAxis,back_star hn hz,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul]
  exact (smul_right_injective _ (inv_ne_zero hm')).eq_iff.symm

#print axioms reflect_eq
#print axioms flip_iff
end Fuglede.Binary

import FugledeCyclic
import FugledeDigitsLift
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic

/-! Multiplication of masks and intersection of common complements. -/
open Finset
namespace Fuglede.Window
open Cyclic Digits
variable {N : ℕ} [NeZero N] {ζ : ℂ}
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- A nonzero window for the mask of S, expressed on differences of
arbitrary labelled points. No algebraic structure of the window is used. -/
def Free (ζ : ℂ) (S : K → ℕ) (L : Finset (ZMod N)) : Prop :=
  ∀ (g : ZMod N) (x y : ℕ), g - (x : ZMod N) ∈ L → g - (y : ZMod N) ∈ L →
      (∑ k, (ζ^x / ζ^y)^(S k)) ≠ 0

def inside (A : I → ℕ) (L : Finset (ZMod N)) (g : ZMod N) : Finset I :=
  univ.filter fun i => g - (A i : ZMod N) ∈ L

def sumList (S : K → ℕ) (F : J → ℕ) (z : K × J) := S z.1 + F z.2

omit [NeZero N] in
theorem cancel_window {A : I → ℕ} {S : K → ℕ} {F : J → ℕ}
    (L : Finset (ZMod N)) (hl : Free ζ S L) (hs : rows ζ A (sumList S F))
    (g : ZMod N) :
    rows ζ (fun i : inside A L g => A i.val) F := by
  intro i j hij
  have h := hs i.val j.val (fun e => hij (Subtype.ext e))
  simp only [← div_pow] at h
  simp only [sumList, Fintype.sum_prod_type, pow_add, ← mul_sum, ← sum_mul] at h
  simp only [← div_pow]
  exact (mul_eq_zero.mp h).resolve_left
    (hl g _ _ (mem_filter.mp i.property).2 (mem_filter.mp j.property).2)

theorem capacity (A : I → ℕ) (F : J → ℕ) (hz : ζ ≠ 0)
    (hm : Fintype.card J ≠ 0) (hs : rows ζ A F) : Fintype.card I ≤ Fintype.card J := by
  classical
  let U := fourier ζ A F
  let V : Matrix J I ℂ := Matrix.of fun j i => (U i j)⁻¹ / Fintype.card J
  have hu : U * V = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [V, Matrix.of_apply, ← mul_div_assoc, ← div_eq_mul_inv]
    split
    next he =>
      subst k
      have hn (j : J) : U i j ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hz)
      simp only [div_self (hn _),sum_const,card_univ,nsmul_eq_mul]
      rw [← mul_div_assoc,mul_one,div_self (Nat.cast_ne_zero.mpr hm)]
    next he =>
      have ho := hs i k he
      simp only [U,fourier,Matrix.of_apply,div_eq_mul_inv,← sum_mul] at ho ⊢
      rw [ho,zero_mul]
  have hi : Function.Injective V.mulVecLin := by
    intro i j h
    have hh := congrArg (fun x => U.mulVec x) h
    change U.mulVec (V.mulVec i) = U.mulVec (V.mulVec j) at hh
    simpa only [Matrix.mulVec_mulVec,hu,Matrix.one_mulVec] using hh
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

theorem total (A : I → ℕ) (L : Finset (ZMod N)) :
    ∑ g, (inside A L g).card = Fintype.card I * L.card := by
  have h (i : I) : ∑ g : ZMod N, (if g - (A i : ZMod N) ∈ L then 1 else 0 : ℕ) = L.card := by
    refine Eq.trans (Fintype.sum_equiv (Equiv.subRight (A i : ZMod N)) _
      (fun y => if y ∈ L then (1:ℕ) else 0) (fun _ => rfl)) ?_
    simp
  simp only [inside,card_filter]
  rw [sum_comm]
  simp_rw [h]
  simp

theorem saturated {A : I → ℕ} {S : K → ℕ} {F : J → ℕ}
    (L : Finset (ZMod N)) (hl : Free ζ S L)
    (ha : Fintype.card I = Fintype.card K * Fintype.card J)
    (hL : Fintype.card K * L.card = N) (hz : ζ ≠ 0)
    (hm : Fintype.card J ≠ 0) (hs : rows ζ A (sumList S F))
    (g : ZMod N) :
    Fintype.card (inside A L g) = Fintype.card J ∧
    rows ζ (fun i : inside A L g => A i.val) F := by
  have hc (t : ZMod N) : (inside A L t).card ≤ Fintype.card J := by
    rw [← Fintype.card_coe]
    exact capacity _ F hz hm (cancel_window L hl hs t)
  refine ⟨?_,cancel_window L hl hs g⟩
  rw [Fintype.card_coe]
  apply le_antisymm (hc g)
  by_contra! hn
  have hv : ∑ t, (inside A L t).card < ∑ _t : ZMod N, Fintype.card J :=
    sum_lt_sum (fun t _ => hc t) ⟨g,mem_univ _,hn⟩
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul,total,ha,mul_right_comm,hL] at hv
  exact hv.false

#print axioms saturated

/-- The quantification over subsets of labels suffices, so there is no
universe restriction on I. -/
def UniversalOn (A : I → ℕ) (F : J → ℕ) (ζ : ℂ) (M : Set (ZMod N)) : Prop :=
  ∀ T : Finset I, Fintype.card T = Fintype.card J →
    rows ζ (fun i : T => A i.val) F →
    Tiles (fun i : T => (A i.val : ZMod N)) M

theorem intersection {A : I → ℕ} {S : K → ℕ} {F : J → ℕ}
    (L : Finset (ZMod N)) (hl : Free ζ S L)
    (ha : Fintype.card I = Fintype.card K * Fintype.card J)
    (hL : Fintype.card K * L.card = N) (hz : ζ ≠ 0)
    (hm : Fintype.card J ≠ 0) (hs : rows ζ A (sumList S F))
    (M : Set (ZMod N)) (hu : UniversalOn A F ζ M) :
    Tiles (fun i => (A i : ZMod N)) ((L : Set (ZMod N)) ∩ M) := by
  intro g
  obtain ⟨he,hf⟩ := saturated L hl ha hL hz hm hs g
  obtain ⟨i,hi,huniq⟩ := hu (inside A L g) he hf g
  refine ⟨i.val,⟨(mem_filter.mp i.property).2,hi⟩,?_⟩
  intro j hj
  have hj' : j ∈ inside A L g := mem_filter.mpr ⟨mem_univ j,hj.1⟩
  exact congrArg Subtype.val (huniq ⟨j,hj'⟩ hj.2)

#print axioms intersection
end Fuglede.Window

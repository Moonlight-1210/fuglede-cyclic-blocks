import FugledeThreeTranslates
import FugledeDigitsOdd

/-! Prime-power column transversals and their row capacity. -/

open Finset Fuglede.Cyclic Fuglede.Digits
namespace Fuglede.Three

variable {X : Type*} [Fintype X]
variable {N H K r c e u m : ℕ} {ξ : ℂ}

/-- Size bound using only unnormalised cyclic row orthogonality. -/
theorem row_bound (hm : 0 < m) (hn : 0 < N) (hz : IsPrimitiveRoot ξ N)
    (F : Fin m → ℕ) (A : X → ℕ) (hs : rows ξ A F) :
    Fintype.card X ≤ m := by
  classical
  let U := fourier ξ A F
  let V := Matrix.of fun j i => ((ξ^A i)^F j)⁻¹ / (m:ℂ)
  have hu : U * V = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [U,V,fourier,Matrix.of_apply,← mul_div_assoc,← div_eq_mul_inv,← sum_div]
    by_cases hij : i = j
    · subst j
      have hnz (y : Fin m) : (ξ^A i)^F y ≠ 0 :=
        pow_ne_zero _ (pow_ne_zero _ (hz.ne_zero hn.ne'))
      simp [div_self (hnz _),hm.ne']
    · simp [hs i j hij,hij]
  let L := V.mulVecLin
  have hi : Function.Injective L := by
    intro i j h
    have hh := congrArg (fun x => U.mulVec x) h
    change U.mulVec (V.mulVec i) = U.mulVec (V.mulVec j) at hh
    simpa only [Matrix.mulVec_mulVec,hu,Matrix.one_mulVec] using hh
  simpa only [Module.finrank_pi,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hi

/-- Restriction to a single column residue is impossible for distinct
rows, so the initial c base-r digits of all rows must agree. -/
theorem agree_power (hr : r.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ξ N)
    (he : N = H*r^(c+e)) (F : Fin (r^e) → ℕ) (hf : ∀ i, F i % r^e = i.val)
    (A : X → ℕ) (hA : ∀ i, A i < N) (hs : rows ξ A F) :
    ∀ i j, A i % r^c = A j % r^c := by
  classical
  intro i j
  by_contra h
  have hd : N = H*r^c*r^e := by rw [he,pow_add,mul_assoc]
  have hc := opposite_sum hn hz hA hs hr hd (dvd_mul_left _ H) h 0
  let z : Fin (r^e) := ⟨0,pow_pos hr.pos e⟩
  have ht : fibre F (r^e) 0 = {z} := by
    ext y
    simp only [fibre,mem_filter,mem_univ,true_and,hf,Nat.zero_mod,
      mem_singleton,Fin.ext_iff]
    rfl
  have nx : (Fintype.card X:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  rw [ht,sum_singleton] at hc
  simp [fourier,back,hz.ne_zero hn.ne',nx] at hc

omit [Fintype X] in
/-- A binary cofactor causes no obstruction to injectivity at odd
cardinality. The exponent-zero branch also covers even cardinality. -/
theorem binary_injective (hk : 0 < K) (hk' : K = 2^u * H)
    (hm : 0 < m) (h2 : u = 0 ∨ ¬ 2 ∣ m) (hz : IsPrimitiveRoot ξ K)
    (A : X → ℕ) (B : Fin m → ℕ) (hs : rows ξ A B) :
    Function.Injective (fun i => A i % H) := by
  intro i j hij
  by_contra hne
  let z := ξ^A i / ξ^A j
  have hH : 0 < H := Nat.pos_of_ne_zero (fun e => by simp [hk',e] at hk)
  have hpow : z^(2^u) = 1 := (diff_unity hk hz hH hk' _ _).mpr hij
  have hzero : (∑ w, z^(B w)) = 0 := by
    simpa only [z,div_pow] using hs i j hne
  rcases h2 with h | h
  · rw [h,pow_zero,pow_one] at hpow
    simp [hpow,hm.ne'] at hzero
  · exact h (primary_length Nat.prime_two hpow B hzero)

#print axioms row_bound
#print axioms agree_power
#print axioms binary_injective



variable [NeZero N]

/-- Prime-power capacity from raw cyclic row sums. When the number of
rows reaches the number of centres, all translated top labels are distinct.
The omitted odd part may have arbitrarily many prime factors. -/
theorem power_capacity
    (hr : r.Prime) (hn : 0 < N) (he : N = H * (2^u * r^(c+e)))
    (ho : Odd H) (hc : H.Coprime (2^u * r^(c+e))) (h2 : u = 0 ∨ ¬ 2 ∣ r^e)
    (F : Fin (r^e) → ℕ) (hf : ∀ i, F i % r^e = i.val)
    (A : X → ℕ) (hA : ∀ i, A i < N) (hs : rows (standard N) A F) (g : ZMod N) :
    Fintype.card X ≤ r^e ∧ (Fintype.card X = r^e →
      Function.Injective (fun i => label (r^c) (r^e) (pow_pos hr.pos e) (g - (A i:ZMod N)))) := by
  classical
  have hz : IsPrimitiveRoot (standard N) N := Complex.isPrimitiveRoot_exp _ hn.ne'
  have hm := pow_pos hr.pos e
  refine ⟨row_bound hm hn hz F A hs,?_⟩
  intro hsize
  let K := 2^u * r^(c+e)
  have hk : 0 < K := Nat.mul_pos (pow_pos (by decide) _) (pow_pos hr.pos _)
  have hK : IsPrimitiveRoot (standard K) K := Complex.isPrimitiveRoot_exp _ hk.ne'
  have he' : N = H*2^u*r^(c+e) := by rw [he,mul_assoc]
  have hagree := agree_power hr hn hz he' F hf A hA hs
  let j := Fintype.equivFinOfCardEq hsize
  have hrow : rows (standard N) (fun i => A (j.symm i)) F :=
    fun i k hi => hs _ _ (fun e => hi (j.symm.injective e))
  have hdiv : r^e ∣ K :=
    dvd_trans (pow_dvd_pow r (Nat.le_add_left e c)) (dvd_mul_left ..)
  have hcard : H.Coprime (Fintype.card (Fin (r^e))) := by
    rw [Fintype.card_fin]
    exact hc.of_dvd_right hdiv
  have hpj := odd_project hn he ho hc hcard (fun i => hA (j.symm i)) hrow
    (by rw [Fintype.card_fin]; exact hm.ne')
  have hi := binary_injective hk (show K = 2^u * r^(c+e) from rfl) hm h2 hK _ _ hpj
  intro x y hxy
  have hd : r^c*r^e ∣ N := by rw [← pow_add,he']; exact dvd_mul_left ..
  have hu := translated_label hm hd g hxy (hagree x y)
  apply j.injective
  apply hi
  rw [← pow_add] at hu
  simpa only [Equiv.symm_apply_apply,Nat.mod_mod_of_dvd _ (dvd_mul_left (r^(c+e)) (2^u))]
    using hu

#print axioms power_capacity
end Fuglede.Three


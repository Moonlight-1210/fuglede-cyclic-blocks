import FugledeCyclic

/-! The first noncommuting cut. Only one congruence class of frequencies
survives after restricting the row sum. -/

namespace Fuglede.Cyclic
open Finset
variable {N p h l d w : ℕ} {ζ : ℂ} {Y : Type*} [Fintype Y]

private theorem gcd_edge (hp : p.Prime) (hw : N = p^h*w*p^(l+1)) (hd : ¬ p ∣ d) :
    N.gcd (p^h*d) = p^h * (w.gcd d) := by
  rw [hw,mul_assoc,Nat.gcd_mul_left]
  congr 1
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have he : ¬ p ∣ (w*p^(l+1)).gcd d := fun h' => hd (dvd_trans h' (Nat.gcd_dvd_right _ _))
    exact ((hp.coprime_iff_not_dvd.mpr he).symm.pow_right (l+1)).dvd_of_dvd_mul_right
      (Nat.gcd_dvd_left _ _)
  · exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)

theorem nonexceptional (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (hw : N = p^h*w*p^(l+1)) (B : Y → ℕ) (hd : ¬ p ∣ d)
    (hh : ∑ y, (ζ^(p^h*d))^(B y) = 0)
    (t : ℕ) (ht : ¬ p ∣ d + w*t) :
    ∑ y, (ζ^(p^h*d))^(B y) * ((ζ^(p^h*w))^t)^(B y) = 0 := by
  have hne (a : ℕ) (ha : ¬ p ∣ a) : p^h*a ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hp.ne_zero) (fun e => ha (e ▸ dvd_zero _))
  have hg : N.gcd (p^h*(d+w*t)) = N.gcd (p^h*d) := by
    rw [gcd_edge hp hw ht,gcd_edge hp hw hd,mul_comm w t,Nat.gcd_add_mul_right_right]
  have hs := transport hn hz B (hne _ hd) (hne _ ht) hg hh
  simpa only [mul_add,← mul_assoc,pow_add,pow_mul _ (p^h*w) t,mul_pow] using hs

/-- The column labels are v + p^l w j. When w is a unit modulo p this
parametrises exactly the p children of v, and the phase is the usual
p-Fourier phase with row difference d. -/
theorem edge_response (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (hw : N = p^h*w*p^(l+1)) (B : Y → ℕ) (hd : ¬ p ∣ d)
    (hh : ∑ y, (ζ^(p^h*d))^(B y) = 0)
    (v j : ℕ) :
    let ξ := ζ^(p^h*w)
    let η := ξ^(p^l)
    (∑ y ∈ fibre B (p^(l+1)) (v + p^l * (w*j)), (ζ^(p^h*d))^(B y)) =
      η^(d*j) * ∑ y ∈ fibre B (p^(l+1)) v, (ζ^(p^h*d))^(B y) := by
  intro ξ η
  have hξ : IsPrimitiveRoot ξ (p^(l+1)) := hz.pow hn hw
  have hη : IsPrimitiveRoot η p := hξ.pow (pow_pos hp.pos _) (pow_succ _ _)
  have hpos := pow_pos hp.pos (l+1)
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R:=ℂ) |>.mpr hpos.ne')
  unfold fibre
  rw [mul_left_comm _ (η^(d*j)), filter_fourier hpos hξ, filter_fourier hpos hξ, mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases ht : p ∣ d + w*t
  · have hden : (ξ^(v+p^l*(w*j)))^t = (ξ^v)^t * η^(w*t*j) := by
      rw [pow_add,mul_pow,pow_mul ξ (p^l),← pow_mul _ (w*j) t,mul_right_comm w j t]
    have hunit : η^(d*j) * η^(w*t*j) = 1 := by
      rw [← pow_add,← add_mul]
      exact (hη.pow_eq_one_iff_dvd _).mpr (dvd_mul_of_dvd_left ht _)
    have hrep : η^(d*j) = (η^(w*t*j))⁻¹ := eq_inv_of_mul_eq_one_left hunit
    rw [hden,hrep,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
    ring
  · have he := nonexceptional hp hn hz hw B hd hh t ht
    unfold ξ
    rw [he,zero_div,zero_div,mul_zero]

#print axioms nonexceptional
#print axioms edge_response

/-- Vanishing of every restricted sum is exactly vanishing on the
whole frequency coset. This direction also tests a proposed deletion. -/
theorem band_iff {D b c : ℕ} (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (hw : N = D*b) (hb : 0 < b) (B : Y → ℕ) :
    (∀ v, ∑ y ∈ fibre B b v, (ζ^c)^B y = 0) ↔
    (∀ t, ∑ y, (ζ^(c + D*t))^B y = 0) := by
  have hξ : IsPrimitiveRoot (ζ^D) b := hz.pow hn hw
  constructor
  · intro hf t
    have he (y : Y) : (ζ^(c+D*t))^B y =
        ∑ v ∈ range b, ((ζ^D)^v)^t * (if B y % b = v % b then (ζ^c)^B y else 0) := by
      rw [sum_eq_single (B y % b)]
      · rw [Nat.mod_mod, if_pos rfl, pow_add,mul_pow,pow_mul ζ D t,
          ← pow_mul (ζ^D) t (B y),mul_comm t,pow_mul,← pow_eq_pow_mod (B y) hξ.pow_eq_one,
          mul_comm]
      · intro v hv hne
        rw [Nat.mod_eq_of_lt (mem_range.mp hv),if_neg (Ne.symm hne),mul_zero]
      · intro h
        exact (h (mem_range.mpr (Nat.mod_lt _ hb))).elim
    simp_rw [he]
    rw [sum_comm]
    apply sum_eq_zero
    intro v _
    rw [← mul_sum,← sum_filter,show (∑ y ∈ univ.filter (fun y => B y % b = v % b),
      (ζ^c)^B y) = 0 from hf v,mul_zero]
  · intro hf v
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R:=ℂ) |>.mpr hb.ne')
    unfold fibre
    rw [filter_fourier hb hξ,mul_zero]
    apply sum_eq_zero
    intro t _
    have ht := hf t
    simp only [pow_add, pow_mul ζ D t, mul_pow] at ht
    rw [ht,zero_div]

#print axioms band_iff
end Fuglede.Cyclic

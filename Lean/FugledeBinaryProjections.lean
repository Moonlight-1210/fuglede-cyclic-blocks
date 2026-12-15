import FugledeBinaryCut

/-! Simultaneous deletion at all commuting child cuts. -/
noncomputable section
namespace Fuglede.Binary
open Matrix Finset Fuglede.Digits Fuglede.Blocks Fuglede.Cyclic
open scoped ComplexConjugate

variable {X : Type*} [Fintype X] [DecidableEq X] {p a N w : ℕ}
    {ζ : ℂ} {A B : X → ℕ}

def Compatible (ζ : ℂ) (A B : X → ℕ) (d e : ℕ) : Prop :=
  ∀ u v, axis A d u * dualAxis ζ A B e v = dualAxis ζ A B e v * axis A d u

theorem compatible_iff {d e : ℕ} :
    Compatible ζ A B d e ↔
      ∀ i t, A i % d ≠ A t % d → ∀ v, dualAxis ζ A B e v i t = 0 := by
  constructor
  · intro h i t hit v
    have he := congrArg (fun M : Matrix X X ℂ => M i t) (h (A i) v)
    simpa only [axis,diagonal_mul,mul_diagonal,ite_true,if_neg (Ne.symm hit),
      one_mul,mul_zero] using he
  · intro h u v
    ext i t
    rw [axis,diagonal_mul,mul_diagonal]
    by_cases he : A i % d = A t % d
    · rw [he,mul_comm]
    rw [h i t he v,mul_zero,zero_mul]

theorem Compatible.weighted {d e : ℕ} (h : Compatible ζ A B d e)
    (hn : 0 < N) (hz : IsPrimitiveRoot ζ N) (hm : Fintype.card X ≠ 0) (he : 0 < e)
    {i t : X} (hit : A i % d ≠ A t % d)
    (W : X → ℂ) (hw : ∀ r s, B r % e = B s % e → W r = W s) :
    ∑ r, W r * (fourier ζ A B i r * conj (fourier ζ A B t r)) = 0 := by
  have hv (v : ℕ) :
      ∑ r ∈ fibre B e v, fourier ζ A B i r * conj (fourier ζ A B t r) = 0 := by
    have hh := compatible_iff.mp h i t hit v
    rw [dual_entry] at hh
    have hb (r : X) : back ζ A B r t =
        conj (fourier ζ A B t r) / Fintype.card X := by
      rw [back_star hn hz, Matrix.smul_apply,smul_eq_mul,Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply,Complex.star_def,div_eq_inv_mul]
    simp only [hb,← mul_div_assoc,← sum_div] at hh
    exact (div_eq_zero_iff.mp hh).resolve_right (Nat.cast_ne_zero.mpr hm)
  rw [← sum_fiberwise_of_maps_to (g := fun r => B r % e) (t := range e)
    (fun r _ => mem_range.mpr (Nat.mod_lt _ he))]
  apply sum_eq_zero
  intro v hve
  have hr : (univ.filter fun r => B r % e = v) = fibre B e v := by
    simp [fibre,Nat.mod_eq_of_lt (mem_range.mp hve)]
  rw [hr]
  by_cases hne : (fibre B e v).Nonempty
  · obtain ⟨s,hs⟩ := hne
    calc
      _ = ∑ r ∈ fibre B e v, W s * (fourier ζ A B i r * conj (fourier ζ A B t r)) := by
        apply sum_congr rfl
        intro r hh
        rw [hw r s ((mem_filter.mp hh).2.trans (mem_filter.mp hs).2.symm)]
      _ = 0 := by rw [← mul_sum,hv,mul_zero]
  · simp [not_nonempty_iff_eq_empty.mp hne]

theorem cuts_reduction (hp : p.Prime) (hn : 0 < N) (he : N = p^a*w) (hw : ¬ p ∣ w)
    (hA : ∀ i, A i < N) (hr : rows (standard N) A B) (hm : Fintype.card X ≠ 0) :
    ∃ (y b : X → ℕ) (A0 : Matrix X X ℂ), (∀ j, B j ≡ w*y j [MOD p^a]) ∧
      (∀ j, B j ≡ p^a*b j [MOD w]) ∧ (∀ i j, A0 i j = (standard w)^(A i * b j)) ∧
      ∀ ks : List ℕ, (∀ k ∈ ks, k < a) → ks.Pairwise (· < ·) →
        (∀ k < a, k ∉ ks → Compatible (standard N) A B (p^(k+1)) (p^(opp a k+1))) →
        ∀ f, Orth (shorter p a A0 A y ks f) := by
  obtain ⟨hz,_,y,b,A0,hy,hb,ht,_,_,hκ,horth⟩ := cyclic_input hp hn he hw hr hm
  refine ⟨y,b,A0,hy,hb,ht,?_⟩
  intro ks hsub hord hdrop f
  let U := fourier (standard N) A B
  let V := shorter p a A0 A y ks f
  let W (i t r : X) := factor hp.pos a f ks (A i) (y r) *
    conj (factor hp.pos a f ks (A t) (y r))
  have hprod (i t r : X) :
      V i r * conj (V t r) = W i t r * (U i r * conj (U t r)) := by
    unfold V U W
    rw [shorter_entry hp.pos a A0 A y ks hsub hord f,
      shorter_entry hp.pos a A0 A y ks hsub hord f, hκ, map_mul]
    ring
  have hU : Orth U := by unfold U; rw [← hκ]; exact horth
  change V * Vᴴ = (Fintype.card X:ℂ) • (1 : Matrix X X ℂ)
  ext i t
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,Complex.star_def,hprod]
  by_cases h : A i % p^a = A t % p^a
  · have hone (r : X) : W i t r = 1 := by
      have hsame : factor hp.pos a f ks (A i) (y r) = factor hp.pos a f ks (A t) (y r) := by
        apply prod_congr rfl
        intro k _
        exact same_row hp.pos f ks _ _ _ _ (Nat.ModEq.of_dvd (Nat.pow_dvd_pow p k.isLt) h)
      unfold W
      rw [hsame,factor_unit]
    simp only [hone,one_mul]
    have hh := congrArg (fun M : Matrix X X ℂ => M i t) hU
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def] using hh
  have hit : i ≠ t := fun e => h (by rw [e])
  rw [Matrix.smul_apply, Matrix.one_apply, if_neg hit, smul_zero]
  obtain ⟨k,hk,ha,ha'⟩ := first_cut h
  let l := if k ∈ ks then opp a k else opp a k + 1
  have hc : Compatible (standard N) A B (p^(k+1)) (p^l) := by
    unfold l
    split
    · have hN : N = p^(k+1)*w*p^opp a k := by
        rw [mul_right_comm,← pow_add,show k+1+opp a k = a by unfold opp; omega,he]
      exact commuting hp hn hz hN hA hr
    next h => exact hdrop k hk h
  apply hc.weighted hn hz hm (pow_pos hp.pos l) ha' (W i t)
  intro r s hrs
  have hl : l ≤ a := by unfold l opp; split <;> omega
  have hy' (x : X) : B x ≡ w*y x [MOD p^l] := (hy x).of_dvd (Nat.pow_dvd_pow p hl)
  have hyx : y r ≡ y s [MOD p^l] :=
    Nat.ModEq.cancel_left_of_coprime ((hp.coprime_iff_not_dvd.mpr hw).pow_left _)
      ((hy' r).symm.trans (Nat.ModEq.trans hrs (hy' s)))
  have hh : y r % p^opp a k = y s % p^opp a k :=
    hyx.of_dvd (Nat.pow_dvd_pow p (by unfold l; split <;> omega))
  have hd : k ∈ ks ∨ y r % p^(opp a k+1) = y s % p^(opp a k+1) := by
    by_cases h : k ∈ ks
    · exact Or.inl h
    exact Or.inr (by simpa only [l,if_neg h,Nat.ModEq] using hyx)
  have hinv (z : X) : conj (factor hp.pos a f ks (A t) (y z)) =
      (factor hp.pos a f ks (A t) (y z))⁻¹ :=
    eq_inv_of_mul_eq_one_right (factor_unit hp.pos a f ks _ _)
  unfold W
  rw [hinv,hinv,← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff
    (factor_ne hp.pos _ _ _ _ _) (factor_ne hp.pos _ _ _ _ _)]
  exact cross_factor hp.pos a f ks _ _ _ _ k ha hh hd

theorem compatible_absent (hp : p.Prime) (hn : 0 < N) (he : N = p^a*w)
    (hz : IsPrimitiveRoot ζ N) (hA : ∀ i, A i < N) (hr : rows ζ A B)
    {k : ℕ} (hk : k < a) (habs : k ∉ both p a A B) :
    Compatible ζ A B (p^(k+1)) (p^(opp a k+1)) := by
  have hN : N = p^k*w*p^(opp a k+1) := by
    rw [mul_right_comm,← pow_add,show k+(opp a k+1) = a by unfold opp; omega,he]
  have hN' : N = p^(k+1)*w*p^opp a k := by
    rw [mul_right_comm,← pow_add,show k+1+opp a k = a by unfold opp; omega,he]
  apply compatible_iff.mpr
  intro i t hit v
  by_cases ha : A i % p^k = A t % p^k
  · rw [dual_entry]
    by_cases hne : (fibre B (p^(opp a k+1)) v).Nonempty
    · obtain ⟨s,hs⟩ := hne
      have hs' := (mem_filter.mp hs).2
      have heq : fibre B (p^(opp a k+1)) v = fibre B (p^opp a k) (B s) := by
        ext r
        simp only [fibre,mem_filter,mem_univ,true_and]
        constructor
        · intro h
          exact Nat.ModEq.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ _)) (h.trans hs'.symm)
        · intro h
          apply Eq.trans _ hs'
          by_contra h'
          exact habs (mem_filter.mpr ⟨mem_range.mpr hk,increase ha hit,increase h h'⟩)
      rw [heq]
      exact opposite_sum hn hz hA hr hp hN' (dvd_mul_right _ _) hit _
    · simp [not_nonempty_iff_eq_empty.mp hne]
  exact compatible_iff.mp (commuting hp hn hz hN hA hr) i t ha v

theorem Compatible.divides {d e : ℕ} (h : Compatible ζ A B d e)
    (hn : 0 < N) (hz : IsPrimitiveRoot ζ N) (hr : rows ζ A B)
    (hm : Fintype.card X ≠ 0) (u v : ℕ) :
    Fintype.card X ∣ (fibre A d u).card * (fibre B e v).card := by
  apply crossed_ranks _ _ (inverses hn hz hr (Equiv.refl X) hm) _ hm
  · intro i y
    have hnz : (ζ^A i)^B y ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (hz.ne_zero hn.ne'))
    simp only [fourier,back,Matrix.of_apply,← mul_div_assoc,mul_inv_cancel₀ hnz,one_div]
  · intro i hi j hj
    have he := compatible_iff.mp h i j (by
      intro hh
      exact hj (mem_filter.mpr ⟨mem_univ _,hh.symm.trans (mem_filter.mp hi).2⟩)) v
    rw [dual_entry] at he
    exact he

#print axioms Compatible.divides
#print axioms compatible_absent
#print axioms compatible_iff
#print axioms Compatible.weighted
#print axioms cuts_reduction
end Fuglede.Binary

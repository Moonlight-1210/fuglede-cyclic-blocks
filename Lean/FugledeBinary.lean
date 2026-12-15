import FugledeBinaryMask
import FugledeWidthBinary

/-!
Restrict the row identity to a column parent at the first differing digit.
The scalar correction is constant across each such parent. No comparison
of singular values is required, including at radix two.
-/
noncomputable section
namespace Fuglede.Binary
open Matrix Finset Fuglede.Digits Fuglede.Blocks Fuglede.Cyclic
open scoped ComplexConjugate

variable {X : Type*} [Fintype X] [DecidableEq X] {p a N w : ℕ} {A B y : X → ℕ}

theorem first_cut {x t : ℕ} (h : x % p^a ≠ t % p^a) :
    ∃ k < a, x % p^k = t % p^k ∧ x % p^(k+1) ≠ t % p^(k+1) := by
  induction a with
  | zero => simp [Nat.mod_one] at h
  | succ a ih =>
    by_cases he : x % p^a = t % p^a
    · exact ⟨a,by omega,he,h⟩
    obtain ⟨k,hk,hh⟩ := ih he
    exact ⟨k,by omega,hh⟩

omit [Fintype X] [DecidableEq X] in
theorem shorter_entry (hp : 0 < p) (a : ℕ) (T : Matrix X X ℂ) (A y : X → ℕ)
    (ks : List ℕ) (hsub : ∀ k ∈ ks, k < a) (hord : ks.Pairwise (· < ·))
    (f : ℕ → ℕ → ℕ) (i j : X) :
    shorter p a T A y ks f i j =
      factor hp a f ks (A i) (y j) * kernel p a T A y i j := by
  have hshort : (paths hp a T A y).mask (selected p a f ks) = shorter p a T A y ks f :=
    recovered hp a T A y f ks hsub hord
  rw [← hshort,← full_character hp a T A y, path_value,path_value]
  have hne : (∏ k : Fin a, pickedEntry hp a (A i) (y j) (fun _ _ => 0) (List.range a) k) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro k _ he
    have ht := pick_unit hp a (A i) (y j) (fun _ _ => 0) (List.range a) k
    rw [he,zero_mul] at ht
    exact zero_ne_one ht
  unfold factor change
  rw [prod_div_distrib,mul_left_comm]
  congr 1
  exact (div_mul_cancel₀ _ hne).symm

omit [DecidableEq X] in
private theorem constant_correction (hp : p.Prime) (hw : ¬ p ∣ w)
    (hy : ∀ z, B z ≡ w*y z [MOD p^a])
    (ks : List ℕ) (hkeep : ∀ k ∈ both p a A B, k ∈ ks)
    (f : ℕ → ℕ → ℕ) (i t : X) (k : ℕ) (hk : k < a)
    (ha : A i % p^k = A t % p^k) (ha' : A i % p^(k+1) ≠ A t % p^(k+1))
    (r s : X) (hB : B r % p^opp a k = B s % p^opp a k) :
    factor hp.pos a f ks (A i) (y r) * conj (factor hp.pos a f ks (A t) (y r)) =
    factor hp.pos a f ks (A i) (y s) * conj (factor hp.pos a f ks (A t) (y s)) := by
  have hc (z : X) : B z ≡ w*y z [MOD p^opp a k] :=
    (hy z).of_dvd (Nat.pow_dvd_pow p (by unfold opp; omega))
  have hh : y r % p^opp a k = y s % p^opp a k :=
    Nat.ModEq.cancel_left_of_coprime ((hp.coprime_iff_not_dvd.mpr hw).pow_left _)
      ((hc r).symm.trans (Nat.ModEq.trans hB (hc s)))
  have hd : k ∈ ks ∨ y r % p^(opp a k+1) = y s % p^(opp a k+1) := by
    by_cases he : y r % p^(opp a k+1) = y s % p^(opp a k+1)
    · exact Or.inr he
    exact Or.inl (hkeep k (mem_both hp hw hy hk ha ha' hh he))
  have hinv (z : X) : conj (factor hp.pos a f ks (A t) (y z)) =
      (factor hp.pos a f ks (A t) (y z))⁻¹ :=
    eq_inv_of_mul_eq_one_right (factor_unit hp.pos a f ks _ _)
  rw [hinv,hinv,← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff
    (factor_ne hp.pos _ _ _ _ _) (factor_ne hp.pos _ _ _ _ _)]
  exact cross_factor hp.pos a f ks _ _ _ _ k ha hh hd

omit [DecidableEq X] in
private theorem restrict_weight (hn : 0 < N) {ζ : ℂ} (hz : IsPrimitiveRoot ζ N)
    (hp : p.Prime) (he : N = p^a*w) (hA : ∀ i, A i < N)
    (hr : rows ζ A B) (hm : Fintype.card X ≠ 0)
    (i t : X) (k : ℕ) (hk : k < a) (ha' : A i % p^(k+1) ≠ A t % p^(k+1))
    (W : X → ℂ) (hW : ∀ r s, B r % p^opp a k = B s % p^opp a k → W r = W s) :
    ∑ r, W r * (fourier ζ A B i r * conj (fourier ζ A B t r)) = 0 := by
  let q := p^opp a k
  have hq : 0 < q := Nat.pow_pos hp.pos
  have hN : N = p^(k+1)*w*p^opp a k := by
    rw [mul_right_comm,← pow_add,show k+1+opp a k = a by unfold opp; omega,he]
  have hsum (v : ℕ) :
      ∑ r ∈ fibre B q v, fourier ζ A B i r * conj (fourier ζ A B t r) = 0 := by
    have h := opposite_sum hn hz hA hr hp hN (dvd_mul_right _ _) ha' v
    have hs (r : X) : (fourier ζ A B t r)⁻¹ = conj (fourier ζ A B t r) := by
      unfold fourier
      rw [Matrix.of_apply,← pow_mul]
      exact (eq_inv_of_mul_eq_one_right (phase_root hn hz _)).symm
    have hb (r : X) : back ζ A B r t =
        conj (fourier ζ A B t r) / Fintype.card X := by rw [← hs]; rfl
    simp only [hb,← mul_div_assoc,← sum_div] at h
    exact (div_eq_zero_iff.mp h).resolve_right (Nat.cast_ne_zero.mpr hm)
  rw [← sum_fiberwise_of_maps_to (g := fun r => B r % q) (t := range q)
    (fun r _ => mem_range.mpr (Nat.mod_lt _ hq))]
  apply sum_eq_zero
  intro v hv
  have hv' := Nat.mod_eq_of_lt (mem_range.mp hv)
  have hh : (univ.filter fun r => B r % q = v) = fibre B q v := by simp [fibre,hv']
  rw [hh]
  by_cases hne : (fibre B q v).Nonempty
  · obtain ⟨s,hs⟩ := hne
    calc
      _ = ∑ r ∈ fibre B q v, W s * (fourier ζ A B i r * conj (fourier ζ A B t r)) := by
        apply sum_congr rfl
        intro r h
        rw [hW r s ((mem_filter.mp h).2.trans (mem_filter.mp hs).2.symm)]
      _ = 0 := by rw [← mul_sum,hsum,mul_zero]
  · simp [not_nonempty_iff_eq_empty.mp hne]

/-- A deletion theorem valid at every prime, including p=2. A position can
be omitted if at least one tree has no branching at its corresponding
depth. The remaining row digits may be shifted by the original prefixes. -/
theorem reduction (hp : p.Prime) (hn : 0 < N) (he : N = p^a*w) (hw : ¬p ∣ w)
    (hA : ∀ i, A i < N) (hr : rows (standard N) A B) (hm : Fintype.card X ≠ 0) :
    ∃ (y b : X → ℕ) (A0 : Matrix X X ℂ), (∀ j, B j ≡ w*y j [MOD p^a]) ∧
      (∀ j, B j ≡ p^a*b j [MOD w]) ∧ (∀ i j, A0 i j = (standard w)^(A i * b j)) ∧
      ∀ ks : List ℕ, (∀ k ∈ ks, k < a) → ks.Pairwise (· < ·) →
        (∀ k ∈ both p a A B, k ∈ ks) → ∀ f, Orth (shorter p a A0 A y ks f) := by
  obtain ⟨hz,_,y,b,A0,hy,hb,ht,_,_,hκ,horth⟩ := cyclic_input hp hn he hw hr hm
  refine ⟨y,b,A0,hy,hb,ht,?_⟩
  intro ks hsub hord hkeep f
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
  · have hit : i ≠ t := fun e => h (by rw [e])
    rw [Matrix.smul_apply, Matrix.one_apply, if_neg hit, smul_zero]
    obtain ⟨k,hk,ha,ha'⟩ := first_cut h
    exact restrict_weight hn hz hp he hA hr hm i t k hk ha' (W i t)
      (constant_correction hp hw hy ks hkeep f i t k hk ha ha')

#print axioms reduction
#print axioms shorter_entry
#print axioms restrict_weight
end Fuglede.Binary


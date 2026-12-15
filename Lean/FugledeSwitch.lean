import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Triangular choice of phases. One bit per parent suffices.
The functions at level k see all earlier bits and no later bits. -/
namespace Fuglede.Switch
open Finset

variable {U : Type*} [Fintype U]

abbrev Choice (U : Type*) := ℕ → U → Bool

structure Scheme (U : Type*) where
  root : ℕ → ℂ
  sep : ∀ k, root k ≠ 1
  lower : Choice U → ℕ → U → ℂ
  nz : ∀ f k u, lower f k u ≠ 0
  past : ∀ f g k, (∀ i < k, f i = g i) → lower f k = lower g k

variable (S : Scheme U)

noncomputable def test (W : ℕ → U → ℂ) (f : Choice U) (k : ℕ) : ℂ :=
  ∑ u, S.lower f k u * (if f k u then S.root k else 1) * W k u

theorem forced (W : ℕ → U → ℂ) (k : ℕ) (hw : ∀ u, W k u = 0) (f : Choice U) :
    test S W f k = 0 := by simp [test,hw]

/-- When the k-th Fourier sum is zero with and without flipping one bit,
the associated parent coefficient vanishes. -/
theorem isolate (W : ℕ → U → ℂ) (k : ℕ) (f : Choice U) (u : U)
    (hz : ∀ g : Choice U, (∀ i < k, f i = g i) → test S W g k = 0) :
    W k u = 0 := by
  classical
  let g : Choice U := fun i v => if i = k then false else f i v
  let b : Choice U := fun i v => if i = k then decide (v = u) else f i v
  have hg : ∀ i < k, f i = g i := fun i hi => by ext v; simp [g,hi.ne]
  have hb : ∀ i < k, f i = b i := fun i hi => by ext v; simp [b,hi.ne]
  have hd := congrArg₂ (· - ·) (hz b hb) (hz g hg)
  unfold test at hd
  rw [← S.past f b k hb, ← S.past f g k hg, ← sum_sub_distrib,
      Fintype.sum_eq_single u] at hd
  · simp only [b,g,if_true,decide_true,sub_zero] at hd
    have he : S.lower f k u * (S.root k - 1) * W k u = 0 := by
      rw [mul_sub,mul_one,sub_mul]
      simpa using hd
    exact (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (S.nz _ _ _) (sub_ne_zero.mpr (S.sep k)))
  · intro v hv
    simp [b,g,hv]

/-- A single choice simultaneously avoids every accidental zero. -/
theorem exact_pattern (W : ℕ → U → ℂ) (n : ℕ) :
    ∃ f : Choice U, ∀ k < n, test S W f k = 0 ↔ ∀ u, W k u = 0 := by
  classical
  induction n with
  | zero => exact ⟨fun _ _ => false,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    have step : ∃ g : Choice U, (∀ i < n, f i = g i) ∧
        (test S W g n = 0 ↔ ∀ u, W n u = 0) := by
      by_cases he : ∀ u, W n u = 0
      · exact ⟨f,fun _ _ => rfl, fun _ => he, fun _ => forced S W n he f⟩
      have hne : ¬ ∀ g : Choice U, (∀ i < n, f i = g i) → test S W g n = 0 :=
        fun hz => he (fun u => isolate S W n f u hz)
      push Not at hne
      obtain ⟨g,hg,hg'⟩ := hne
      exact ⟨g,hg,iff_of_false hg' he⟩
    obtain ⟨g,hg,hg'⟩ := step
    refine ⟨g,?_⟩
    intro k hk
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | h
    · exact hg'
    · have he : test S W g k = test S W f k := by
        unfold test
        rw [← S.past f g k (fun i hi => hg i (hi.trans h)), ← hg k h]
      rw [he, hf k h]

/-- Quota transfer. No upper bound is needed for the compressed patterns. -/
theorem quota (W : ℕ → U → ℂ) (n m : ℕ)
    (Z : Finset ℕ)
    (hZ : ∀ k < n, (∀ u, W k u = 0) → k ∈ Z)
    (h : ∀ f : Choice U, ∃ T : Finset ℕ, m ≤ T.card ∧
      ∀ k ∈ T, k < n ∧ test S W f k = 0) :
    m ≤ Z.card := by
  obtain ⟨f,hf⟩ := exact_pattern S W n
  obtain ⟨T,ht,ht'⟩ := h f
  apply ht.trans (card_le_card ?_)
  intro k hk
  obtain ⟨hk',he⟩ := ht' k hk
  exact hZ k hk' ((hf k hk').mp he)

/-- Transfer of mixed vanishing at every forced pure level.
V contains arbitrary transverse weights and a can restore discarded phases. -/
theorem mixed (W V : ℕ → U → ℂ) (k : ℕ)
    (hw : ∀ u, W k u = 0)
    (hmix : ∀ f : Choice U, test S W f k = 0 → test S V f k = 0)
    (a : U → ℂ) : ∑ u, a u * V k u = 0 := by
  have hv (u : U) : V k u = 0 :=
    isolate S V k (fun _ _ => false) u (fun g _ => hmix g (forced S W k hw g))
  simp [hv]

#print axioms exact_pattern
#print axioms quota
#print axioms mixed
end Fuglede.Switch

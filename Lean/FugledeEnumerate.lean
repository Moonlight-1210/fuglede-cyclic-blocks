import FugledeFiniteTiling

/-! Finite enumeration of the prime-power quotas and all mixed tests.
The arithmetic predicates are parameters, with specifications below. -/
namespace Fuglede.Exact
open Finset Global Digits Cyclic

variable {X : Type*} [Fintype X] {N : ℕ} {A B : X → ℕ}

abbrev Levels (N : ℕ) (s : Finset ℕ) :=
  (q : ↥s) → Fin (N.factorization q.val)

def levels {s : Finset ℕ} (f : Levels N s) (q : ℕ) : ℕ :=
  if h : q ∈ s then (f ⟨q,h⟩).val else 0

def select (N : ℕ) (z : ℕ → ℕ → Bool) (q : ℕ) :=
  (range (N.factorization q)).filter (fun k => z q k)

def tally (m N : ℕ) (z : ℕ → ℕ → Bool) :=
  decide (∀ q ∈ m.primeFactors, m.factorization q ≤ (select N z q).card)

def cross (N : ℕ) (z : ℕ → ℕ → Bool) (mixed : Finset ℕ → (ℕ → ℕ) → Bool) :=
  decide (∀ s ∈ N.primeFactors.powerset, s.Nonempty → ∀ f : Levels N s,
    (∀ q ∈ s, z q (levels f q) = true) → mixed s (levels f) = true)

variable {z : ℕ → ℕ → Bool} {mixed : Finset ℕ → (ℕ → ℕ) → Bool}

theorem tally_iff (hn : 0 < N) (hm : Fintype.card X ≠ 0)
    (hz : ∀ q k, z q k = true ↔ Zero N A q k) :
    tally (Fintype.card X) N z = true ↔ ∀ q, q.Prime → Quotas N A q := by
  simp only [tally,decide_eq_true_eq]
  constructor
  · intro h q hq
    by_cases hd : q ∣ Fintype.card X
    · obtain ⟨T,hs,ht⟩ := exists_subset_card_eq
        (h q (Nat.mem_primeFactors.mpr ⟨hq,hd,hm⟩))
      exact ⟨T,ht,fun k hk => (hz q k).mp (mem_filter.mp (hs hk)).2⟩
    · exact ⟨∅,by rw [card_empty,Nat.factorization_eq_zero_of_not_dvd hd],by simp⟩
  · intro h q hq
    obtain ⟨T,ht,hT⟩ := h q (Nat.mem_primeFactors.mp hq).1
    rw [← ht]
    apply card_le_card
    intro k hk
    have he := hT k hk
    exact mem_filter.mpr ⟨mem_range.mpr ((he.1.pow_dvd_iff_le_factorization hn.ne').mp he.2.1),
      (hz _ _).mpr he⟩

theorem cross_iff (hn : 0 < N) (hz : ∀ q k, z q k = true ↔ Zero N A q k)
    (hw : ∀ s f, (∀ q ∈ s, Nat.Prime q) →
      (mixed s f = true ↔ ∑ i, weight A s f i = 0)) :
    cross N z mixed = true ↔
    ∀ (s : Finset ℕ) (f : ℕ → ℕ), s.Nonempty → (∀ q ∈ s, Zero N A q (f q)) →
      ∑ i, weight A s f i = 0 := by
  simp only [cross,decide_eq_true_eq]
  constructor
  · intro h s f hs hf
    have hq (q : ℕ) (hq : q ∈ s) := (hf q hq).1
    have hlev (q : ℕ) (h : q ∈ s) : f q < N.factorization q :=
      ((hq q h).pow_dvd_iff_le_factorization hn.ne').mp (hf q h).2.1
    let g : Levels N s := fun q => ⟨f q.val,hlev _ q.property⟩
    have he (q : ℕ) (h : q ∈ s) : levels g q = f q := by simp [levels,h,g]
    have hs' : s ⊆ N.primeFactors := fun q h => Nat.mem_primeFactors.mpr
      ⟨hq q h,dvd_trans (dvd_pow_self q (Nat.succ_ne_zero _)) (hf q h).2.1,hn.ne'⟩
    have ha := h s (mem_powerset.mpr hs') hs g (fun q h =>
      (hz _ _).mpr (by rw [he q h]; exact hf q h))
    have ht : weight A s f = weight A s (levels g) := by
      funext i
      apply prod_congr rfl
      intro q h
      rw [he q h]
    rw [ht]
    exact (hw _ _ hq).mp ha
  · intro h s _ hs f hf
    have ht (q : ℕ) (hq : q ∈ s) := (hz _ _).mp (hf q hq)
    exact (hw _ _ (fun q hq => (ht q hq).1)).mpr (h s _ hs ht)

def scan (X : Type*) [Fintype X] [DecidableEq X] (N : ℕ)
    (r : (X → ℕ) → (X → ℕ) → Bool) (c : (X → ℕ) → Bool) :=
  decide (∀ A B : X → Fin N, r (Fin.val ∘ A) (Fin.val ∘ B) = true →
    c (Fin.val ∘ A) = true)

theorem scan_iff [DecidableEq X] {r : (X → ℕ) → (X → ℕ) → Bool} {c : (X → ℕ) → Bool}
    (hr : ∀ A B, r A B = true ↔ rows (standard N) A B)
    (hc : ∀ A, c A = true ↔ CM N A) :
    scan X N r c = true ↔ Test X N := by
  simp only [scan,decide_eq_true_eq]
  constructor
  · intro h A B ha hb hrow
    exact (hc A).mp (h (fun i => ⟨A i,ha i⟩) (fun j => ⟨B j,hb j⟩) ((hr A B).mpr hrow))
  · intro h A B hrow
    exact (hc _).mpr (h _ _ (fun i => (A i).isLt) (fun j => (B j).isLt) ((hr _ _).mp hrow))

#print axioms tally_iff
#print axioms cross_iff
#print axioms scan_iff
end Fuglede.Exact

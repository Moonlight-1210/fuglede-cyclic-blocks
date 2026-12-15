import FugledeDigitsEnd

/-! Test all distinct-prime products on an actual cyclic list.
The one-coordinate test decomposes into a transverse invariant and
the exact RowsCM predicate used by the prefix-choice argument. -/
noncomputable section
open Finset Fuglede.Digits Fuglede.Switch
namespace Fuglede.Global

variable {X : Type*} [Fintype X] {A U : X → ℕ} {N p a w q k n : ℕ}

def phase (A : X → ℕ) (q k : ℕ) (i : X) := root q (k+1) ^ A i

def Zero (N : ℕ) (A : X → ℕ) (q k : ℕ) : Prop :=
  q.Prime ∧ q^(k+1) ∣ N ∧ ∑ i, phase A q k i = 0

def weight (A : X → ℕ) (s : Finset ℕ) (f : ℕ → ℕ) (i : X) :=
  ∏ q ∈ s, phase A q (f q) i

def Quotas (N : ℕ) (A : X → ℕ) (q : ℕ) : Prop :=
  ∃ T : Finset ℕ, T.card = (Fintype.card X).factorization q ∧ ∀ k ∈ T, Zero N A q k

def CM (N : ℕ) (A : X → ℕ) : Prop :=
  (∀ q, q.Prime → Quotas N A q) ∧
  ∀ (s : Finset ℕ) (f : ℕ → ℕ), s.Nonempty → (∀ q ∈ s, Zero N A q (f q)) →
    ∑ i, weight A s f i = 0

def away (p w : ℕ) (A : X → ℕ) : Prop :=
  (∀ q, q.Prime → q ≠ p → Quotas w A q) ∧
  ∀ (s : Finset ℕ) (f : ℕ → ℕ), p ∉ s → s.Nonempty → (∀ q ∈ s, Zero w A q (f q)) →
    ∑ i, weight A s f i = 0

def tests (p w : ℕ) (A : X → ℕ) : Set (X → ℂ) :=
  {v | ∃ (s : Finset ℕ) (f : ℕ → ℕ), p ∉ s ∧ (∀ q ∈ s, Zero w A q (f q)) ∧
      v = weight A s f}

omit [Fintype X] in
theorem phase_mod (hq : q.Prime) (hd : q^(k+1) ∣ w)
    (h : ∀ i, U i ≡ A i [MOD w]) (i : X) : phase U q k i = phase A q k i := by
  unfold phase
  have he := (root_primitive hq.pos (k+1)).pow_eq_one
  rw [pow_eq_pow_mod (U i) he, pow_eq_pow_mod (A i) he, show U i % q^(k+1) = A i % q^(k+1) from Nat.ModEq.of_dvd hd (h i)]

theorem zero_trans (hp : p.Prime) (h : ∀ i, U i ≡ A i [MOD w]) (hne : q ≠ p) :
    Zero (p^a*w) U q k ↔ Zero w A q k := by
  constructor
  · rintro ⟨hq,hd,hz⟩
    have hc := ((Nat.coprime_primes hq hp).mpr hne).pow_right a
    have hd' := (hc.pow_left _).dvd_of_dvd_mul_left hd
    refine ⟨hq,hd',?_⟩
    simp_rw [phase_mod hq hd' h] at hz
    exact hz
  · rintro ⟨hq,hd,hz⟩
    refine ⟨hq,dvd_mul_of_dvd_right hd _,?_⟩
    simp_rw [phase_mod hq hd h]
    exact hz

theorem weight_mod (h : ∀ i, U i ≡ A i [MOD w]) {s : Finset ℕ} {f : ℕ → ℕ}
    (hs : ∀ q ∈ s, Zero w A q (f q)) : weight U s f = weight A s f := by
  funext i
  exact prod_congr rfl (fun q hq => phase_mod (hs q hq).1 (hs q hq).2.1 h i)

theorem zero_axis (hp : p.Prime) (hw : ¬p ∣ w)
    {V : X → Fin (p^a)} (h : ∀ i, U i ≡ (V i).val [MOD p^a]) :
    Zero (p^a*w) U p k ↔ k < a ∧ original p V (fun _ => 1) k = 0 := by
  have he (hk : k < a) : (∑ i, phase U p k i) = original p V (fun _ => 1) k := by
    simp only [original,mul_one]
    exact sum_congr rfl fun i _ => phase_mod hp (Nat.pow_dvd_pow p hk) h i
  constructor
  · rintro ⟨_,hd,hz⟩
    have hd' := ((hp.coprime_iff_not_dvd.mpr hw).pow_left _).dvd_of_dvd_mul_right hd
    have hk : k < a := (pow_dvd_pow_iff hp.ne_zero (by simpa using hp.ne_one)).mp hd'
    exact ⟨hk,(he hk).symm.trans hz⟩
  · rintro ⟨hk,hz⟩
    exact ⟨hp,dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ hk) _,(he hk).trans hz⟩

theorem split (hp : p.Prime) (hw : ¬p ∣ w) {V : X → Fin (p^a)}
    (h : ∀ i, U i ≡ A i [MOD w]) (hv : ∀ i, U i ≡ (V i).val [MOD p^a]) :
    CM (p^a*w) U ↔ away p w A ∧ RowsCM p a V (tests p w A) := by
  have ht (s : Finset ℕ) (f : ℕ → ℕ) (hs : p ∉ s) :
      (∀ q ∈ s, Zero (p^a*w) U q (f q)) ↔ (∀ q ∈ s, Zero w A q (f q)) := by
    exact forall_congr' fun q => forall_congr' fun hq =>
      zero_trans hp h (fun he => hs (he ▸ hq))
  have hwgt (s : Finset ℕ) (f : ℕ → ℕ) (hs : p ∉ s)
      (hz : ∀ q ∈ s, Zero w A q (f q)) (k : ℕ) (hk : k < a) :
      ∑ i, weight U (insert p s) (Function.update f p k) i =
        original p V (weight A s f) k := by
    rw [← weight_mod h hz]
    apply sum_congr rfl
    intro i _
    unfold weight
    rw [prod_insert hs,Function.update_self]
    refine congrArg₂ (· * ·) (phase_mod hp (Nat.pow_dvd_pow p hk) hv i) ?_
    apply prod_congr rfl
    intro q hq
    rw [Function.update_of_ne (show q ≠ p from fun e => hs (e ▸ hq))]
  constructor
  · rintro ⟨hQ,hM⟩
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro q hq he
      obtain ⟨T,ht',hT⟩ := hQ q hq
      exact ⟨T,ht',fun k hk => (zero_trans hp h he).mp (hT k hk)⟩
    · intro s f hs hn hz
      rw [← weight_mod h hz]
      exact hM s f hn ((ht s f hs).mpr hz)
    · obtain ⟨T,ht',hT⟩ := hQ p hp
      exact ⟨T,ht',fun k hk => (zero_axis hp hw hv).mp (hT k hk)⟩
    · rintro _ ⟨s,f,hs,hz,rfl⟩ k hk hz'
      rw [← hwgt s f hs hz k hk]
      apply hM _ _ (insert_nonempty ..)
      intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · rw [Function.update_self]
        exact (zero_axis hp hw hv).mpr ⟨hk,hz'⟩
      · rw [Function.update_of_ne (show q ≠ p from fun e => hs (e ▸ hq))]
        exact (ht s f hs).mpr hz q hq
  · rintro ⟨⟨hQ,hM⟩,⟨T,ht',hT⟩,hW⟩
    constructor
    · intro q hq
      by_cases he : q = p
      · subst q
        exact ⟨T,ht',fun k hk => (zero_axis hp hw hv).mpr (hT k hk)⟩
      obtain ⟨D,hd,hD⟩ := hQ q hq he
      exact ⟨D,hd,fun k hk => (zero_trans hp h he).mpr (hD k hk)⟩
    · intro s f hn hz
      by_cases hs : p ∈ s
      · have hne := notMem_erase p s
        have hz' := (ht (s.erase p) f hne).mp (fun q hq => hz q (mem_of_mem_erase hq))
        obtain ⟨hk,hk'⟩ := (zero_axis hp hw hv).mp (hz p hs)
        have he := hwgt _ f hne hz' (f p) hk
        rw [insert_erase hs,Function.update_eq_self] at he
        rw [he]
        exact hW _ ⟨_,_,hne,hz',rfl⟩ _ hk hk'
      · have hz' := (ht s f hs).mp hz
        rw [weight_mod h hz']
        exact hM _ _ hs hn hz'

#print axioms split
end Fuglede.Global

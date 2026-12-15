import FugledeComplementRoot

/-! The complementary digit family for the finite cyclic CM criterion. -/

open Finset
namespace Fuglede.Global
noncomputable section

variable {X : Type*} [Fintype X] {A : X → ℕ} {N m : ℕ}

/-- Select one valid set of pure zeros of the required cardinality for
each prime. This step uses only the first half of CM. -/
theorem quota_family (hn : 0 < N) (hcm : CM N A) :
    ∃ T : ℕ → Finset ℕ, ∀ p, (T p).card = (Fintype.card X).factorization p ∧
      T p ⊆ range (N.factorization p) ∧ ∀ k ∈ T p, Zero N A p k := by
  have h (p : ℕ) : ∃ s : Finset ℕ, s.card = (Fintype.card X).factorization p ∧
      s ⊆ range (N.factorization p) ∧ ∀ k ∈ s, Zero N A p k := by
    by_cases hp : p.Prime
    · obtain ⟨s,hs,hz⟩ := hcm.1 p hp
      refine ⟨s,hs,?_,hz⟩
      exact fun k hk => mem_range.mpr
        ((hp.pow_dvd_iff_le_factorization hn.ne').mp (hz k hk).2.1)
    · refine ⟨∅,?_,empty_subset _,by simp⟩
      rw [card_empty, Nat.factorization_eq_zero_of_not_prime _ hp]
  choose T hT using h
  exact ⟨T,hT⟩

def holes (N : ℕ) (T : ℕ → Finset ℕ) (p : ℕ) : Finset ℕ := range (N.factorization p) \ T p

abbrev DigitFamily (N : ℕ) (T : ℕ → Finset ℕ) :=
  (p : ↥N.primeFactors) → ↥(holes N T p.val) → Fin p.val

def digits (N : ℕ) (T : ℕ → Finset ℕ) (x : DigitFamily N T) : ℕ :=
  ∑ p, ∑ k, N / p.val^(N.factorization p.val) * p.val^k.val * (x p k).val

theorem family_card (hn : 0 < N) (hm : m ≠ 0) (T : ℕ → Finset ℕ)
    (hT : ∀ p, (T p).card = m.factorization p)
    (hsub : ∀ p, T p ⊆ range (N.factorization p)) :
    m * Fintype.card (DigitFamily N T) = N := by
  have hh (p : ℕ) : (holes N T p).card + m.factorization p = N.factorization p := by
    rw [← hT p, holes, card_sdiff_add_card_eq_card (hsub p), card_range]
  have hd : m ∣ N := (Nat.factorization_le_iff_dvd hm hn.ne').mp
    (fun p => (Nat.le_add_left _ _).trans_eq (hh p))
  have hm' : m = ∏ p : ↥N.primeFactors, p.val ^ m.factorization p.val := by
    calc
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p := Nat.prod_primeFactors_pow_factorization hm
      _ = ∏ p ∈ N.primeFactors, p ^ m.factorization p := by
        apply prod_subset (Nat.primeFactors_mono hd hn.ne')
        intro p hp hpm
        have hpn : ¬p ∣ m := fun h =>
          hpm (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,h,hm⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hpn, pow_zero]
      _ = _ := prod_subtype _ (fun _ => Iff.rfl) _
  have hn' : N = ∏ p : ↥N.primeFactors, p.val ^ N.factorization p.val :=
    (Nat.prod_primeFactors_pow_factorization hn.ne').trans
      (prod_subtype _ (fun _ => Iff.rfl) _)
  have hcard : Fintype.card (DigitFamily N T) =
      ∏ p : ↥N.primeFactors, p.val ^ (holes N T p.val).card := by
    unfold DigitFamily
    rw [Fintype.card_pi]
    apply Fintype.prod_congr
    intro p
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  calc
    _ = (∏ p : ↥N.primeFactors, p.val ^ (holes N T p.val).card) *
        (∏ p : ↥N.primeFactors, p.val ^ m.factorization p.val) := by rw [hcard, ← hm', mul_comm]
    _ = _ := by
      rw [← prod_mul_distrib]
      simp only [← pow_add,hh]
      exact hn'.symm

theorem digit_product (N : ℕ) (T : ℕ → Finset ℕ) (z : ℂ) :
    ∑ x, z ^ digits N T x =
      ∏ p : ↥N.primeFactors, ∏ k : ↥(holes N T p.val),
        ∑ i : Fin p.val, z ^ (N / p.val^(N.factorization p.val) * p.val^k.val * i.val) := by
  simp only [digits, ← prod_pow_eq_pow_sum, Fintype.prod_sum]

/-- The finite complementary list with all missing prime-power tests.
Its product size is exactly the group order. -/
theorem complement (hn : 0 < N) (hm : Fintype.card X ≠ 0) (hcm : CM N A) :
    ∃ (Y : Type) (_ : Fintype Y) (C : Y → ℕ), Fintype.card X * Fintype.card Y = N ∧
      ∀ d, d ∣ N → ∀ z : ℂ, IsPrimitiveRoot z d → ∀ p : ℕ, p.Prime → p ∣ d →
      ¬ Zero N A p (d.factorization p - 1) → ∑ j, z^(C j) = 0 := by
  obtain ⟨T,hT⟩ := quota_family hn hcm
  refine ⟨DigitFamily N T, inferInstance, digits N T,
    family_card hn hm T (fun p => (hT p).1) (fun p => (hT p).2.1), ?_⟩
  intro d hd z hz p hp hpd hno
  have hd0 := (Nat.pos_of_dvd_of_pos hd hn).ne'
  have hpN : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,dvd_trans hpd hd,hn.ne'⟩
  have hpos := hp.factorization_pos_of_dvd hd0 hpd
  have hle := ((Nat.factorization_le_iff_dvd hd0 hn.ne').mpr hd) p
  have hk : d.factorization p - 1 ∈ holes N T p := mem_sdiff.mpr
    ⟨mem_range.mpr (by omega), fun h => hno ((hT p).2.2 _ h)⟩
  rw [digit_product]
  apply prod_eq_zero (mem_univ (⟨p,hpN⟩ : ↥N.primeFactors))
  apply prod_eq_zero (mem_univ (⟨_,hk⟩ : ↥(holes N T p)))
  exact digit_zero hn hd hz hp (Nat.sub_add_cancel hpos).symm

#print axioms family_card
#print axioms digit_product
#print axioms complement

end
end Fuglede.Global


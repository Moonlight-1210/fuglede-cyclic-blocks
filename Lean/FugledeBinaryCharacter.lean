import FugledeGlobal

/-! Transport the mixed zero in the CM tests to every character of the same order. -/
namespace Fuglede.Global
open Fuglede.Digits Finset Polynomial

theorem primitive_product (s : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) :
    IsPrimitiveRoot (∏ p ∈ s, root p (e p)) (∏ p ∈ s, p ^ e p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp' := hs p (mem_insert_self ..)
    have hq : ∀ q ∈ s, q.Prime := fun q h => hs q (mem_insert_of_mem h)
    have hc : (p ^ e p).Coprime (∏ q ∈ s, q ^ e q) := by
      apply Nat.Coprime.prod_right
      intro q h
      exact (((Nat.coprime_primes hp' (hq q h)).mpr
        (fun he => hp (he.symm ▸ h))).pow_left _).pow_right _
    have h₁ := (root_primitive hp'.pos (e p)).eq_orderOf
    have h₂ := (ih hq).eq_orderOf
    rw [h₁,h₂] at hc
    rw [prod_insert hp,prod_insert hp,h₁,h₂,
      ← (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime hc]
    exact IsPrimitiveRoot.orderOf _

variable {Y : Type*} [Fintype Y] {N d t : ℕ} {A : Y → ℕ} {z z' : ℂ}

theorem transport_primitive (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (hz' : IsPrimitiveRoot z' d) (h : ∑ i, z ^ A i = 0) : ∑ i, z' ^ A i = 0 := by
  let P : ℚ[X] := ∑ i, X ^ (A i)
  have ev (x : ℂ) : aeval x P = ∑ i, x ^ A i := by simp [P]
  rw [← ev, ← minpoly.dvd_iff, ← cyclotomic_eq_minpoly_rat hz' hd,
    cyclotomic_eq_minpoly_rat hz hd, minpoly.dvd_iff, ev, h]

theorem CM.vanish (h : CM N A) (hd : 1 < d) (hz : IsPrimitiveRoot z d)
    (hbase : ∀ p ∈ d.primeFactors, Zero N A p (d.factorization p - 1)) :
    ∑ i, z ^ A i = 0 := by
  let f := fun p => d.factorization p - 1
  have hmix := h.2 d.primeFactors f (Nat.nonempty_primeFactors.mpr hd) hbase
  have hd' : 0 < d := by omega
  have hprod := primitive_product d.primeFactors d.factorization
    (fun _ hp => (Nat.mem_primeFactors.mp hp).1)
  rw [← Nat.prod_primeFactors_pow_factorization hd'.ne'] at hprod
  apply transport_primitive hd' hprod hz
  rw [← hmix]
  apply sum_congr rfl
  intro i _
  rw [← Finset.prod_pow]
  refine prod_congr rfl ?_
  intro p hp
  obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
  have hle := (Nat.factorization_le_iff_dvd hpr.ne_zero hd'.ne').mpr hdiv p
  rw [hpr.factorization,Finsupp.single_eq_same] at hle
  unfold phase f
  rw [Nat.sub_add_cancel hle]

theorem CM.frequency (h : CM N A) (hn : 0 < N) (ht : 0 < t) (hlt : t < N)
    (hd : orderOf (standard N ^ t) = d)
    (hbase : ∀ p ∈ d.primeFactors, Zero N A p (d.factorization p - 1)) :
    ∑ i, (standard N ^ t) ^ A i = 0 := by
  have hz : IsPrimitiveRoot (standard N) N := Complex.isPrimitiveRoot_exp _ hn.ne'
  have hfin : IsOfFinOrder (standard N ^ t) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨N,hn,by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]⟩
  have he := IsPrimitiveRoot.orderOf (standard N ^ t)
  have hpos := hfin.orderOf_pos
  have hne := mt orderOf_eq_one_iff.mp (hz.pow_ne_one_of_pos_of_lt ht.ne' hlt)
  rw [hd] at he hpos hne
  exact h.vanish (by omega) he hbase

#print axioms primitive_product
#print axioms CM.vanish
#print axioms CM.frequency
end Fuglede.Global

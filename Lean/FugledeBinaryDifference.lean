import FugledeBinaryCharacter

/-!
# Exact zero testing by cyclic differences

The integer coefficients below are the residue sums of
P(X) multiplied by all factors (1-X^(n/p)), p a prime divisor of n.
At nonprimitive roots at least one factor vanishes. At primitive roots
none does, so the n-fold Fourier inversion gives an exact test.
-/
namespace Fuglede.Exact
open Fuglede.Digits Fuglede.Global Finset

variable {I : Type*} [Fintype I] {n : ℕ} {A : I → ℕ} {z : ℂ}

def shift (n : ℕ) (t : Finset ℕ) := ∑ p ∈ t, n / p

def coeffOn (P : Finset (Finset ℕ)) (n : ℕ) (A : I → ℕ) (v : ℕ) : ℤ :=
  ∑ t ∈ P, (-1:ℤ)^t.card *
    ∑ i, if (A i + shift n t) % n = v % n then (1:ℤ) else 0

def coeff (n : ℕ) (A : I → ℕ) (v : ℕ) : ℤ :=
  coeffOn n.primeFactors.powerset n A v

/-- Test the smaller of the ambient interval and the list of possible
nonzero coefficients. The support list may have repetitions. -/
def check (n : ℕ) (A : I → ℕ) : Bool :=
  let P := n.primeFactors.powerset
  if n ≤ P.card * Fintype.card I then
    decide (∀ v ∈ range n, coeffOn P n A v = 0)
  else
    decide (∀ t ∈ P, ∀ i, coeffOn P n A ((A i + shift n t) % n) = 0)

theorem check_support (hn : 0 < n) :
    check n A = true ↔ ∀ v ∈ range n, coeff n A v = 0 := by
  dsimp only [check,coeff]
  split
  · rw [decide_eq_true_eq]
  rw [decide_eq_true_eq]
  refine ⟨?_,fun h _ _ _ => h _ (mem_range.mpr (Nat.mod_lt _ hn))⟩
  intro h v hv
  by_cases he : ∃ t ∈ n.primeFactors.powerset, ∃ i, (A i + shift n t) % n = v
  · obtain ⟨t,ht,i,rfl⟩ := he
    exact h t ht i
  unfold coeffOn
  apply sum_eq_zero
  intro t ht
  rw [Nat.mod_eq_of_lt (mem_range.mp hv)]
  have hz (i : I) : (A i + shift n t) % n ≠ v := fun h' => he ⟨t,ht,i,h'⟩
  simp only [if_neg (hz _), sum_const_zero,mul_zero]

noncomputable def value (n : ℕ) (A : I → ℕ) (z : ℂ) : ℂ :=
  (∏ p ∈ n.primeFactors, (1 - z ^ (n/p))) * ∑ i, z ^ A i

theorem expansion (n : ℕ) (A : I → ℕ) (z : ℂ) :
    value n A z = ∑ t ∈ n.primeFactors.powerset, (-1:ℂ)^t.card *
      ∑ i, z ^ (A i + shift n t) := by
  rw [value,prod_sub (fun _ => (1:ℂ)) (fun p => z^(n/p)),sum_mul]
  apply sum_congr rfl
  intro t _
  simp only [prod_const_one, mul_one, prod_pow_eq_pow_sum, shift, pow_add, ← sum_mul]
  ring

theorem inverse (hn : 0 < n) (hz : IsPrimitiveRoot z n) (A : I → ℕ) (v : ℕ) :
    (n:ℂ) * (coeff n A v:ℂ) = ∑ j ∈ range n, value n A (z^j) / (z^v)^j := by
  unfold coeff coeffOn
  push_cast
  simp_rw [expansion, Finset.sum_div]
  rw [mul_sum,sum_comm (s := range n)]
  apply sum_congr rfl
  intro t _
  have h := Cyclic.filter_fourier hn hz (fun i => A i + shift n t) (fun _ => (1:ℂ)) v
  rw [sum_filter] at h
  simp only [one_mul] at h
  rw [mul_left_comm, h, mul_sum]
  simp only [mul_div_assoc]

theorem direct (hn : 0 < n) (hz : IsPrimitiveRoot z n) (A : I → ℕ) :
    ∑ v ∈ range n, (coeff n A v:ℂ) * z^v = value n A z := by
  unfold coeff coeffOn
  push_cast
  rw [expansion]
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  simp_rw [mul_assoc,← mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h (v : ℕ) (hv : v ∈ range n) : v % n = v := Nat.mod_eq_of_lt (mem_range.mp hv)
  calc
    _ = ∑ v ∈ range n, if (A i + shift n t) % n = v then z^v else 0 := by
      apply sum_congr rfl
      intro v hv
      simp only [h v hv, ite_mul,one_mul,zero_mul]
    _ = z ^ (A i + shift n t) := by
      rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.mod_lt _ hn)),← pow_eq_pow_mod _ hz.pow_eq_one]

theorem value_zero (hn : 0 < n) (hz : IsPrimitiveRoot z n) (h : ∑ i, z ^ A i = 0)
    (j : ℕ) : value n A (z^j) = 0 := by
  by_cases hc : j.Coprime n
  · rw [value, transport_primitive hn hz (hz.pow_of_coprime j hc) h, mul_zero]
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (mt Nat.coprime_iff_gcd_eq_one.mpr hc)
  have hpn := dvd_trans hdiv (Nat.gcd_dvd_right j n)
  obtain ⟨c,hc'⟩ := dvd_trans hdiv (Nat.gcd_dvd_left j n)
  have he : (z^j)^(n/p) = 1 := by
    rw [← pow_mul,hc',Nat.mul_comm p c,mul_assoc,Nat.mul_div_cancel' hpn,
      Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  rw [value,prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩)
    (show 1-(z^j)^(n/p)=0 by rw [he,sub_self]),zero_mul]

theorem check_iff (hn : 0 < n) (hz : IsPrimitiveRoot z n) :
    check n A = true ↔ ∑ i, z ^ A i = 0 := by
  rw [check_support hn]
  constructor
  · intro h
    have hne : (∏ p ∈ n.primeFactors, (1 - z ^ (n/p))) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro p hp
      obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
      exact sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt
        (Nat.div_pos (Nat.le_of_dvd hn hdiv) hpr.pos).ne' (Nat.div_lt_self hn hpr.one_lt)).symm
    have hv : value n A z = 0 := by
      rw [← direct hn hz]
      exact sum_eq_zero fun v hv => by rw [h v hv,Int.cast_zero,zero_mul]
    exact (mul_eq_zero.mp hv).resolve_left hne
  · intro h v _
    have he := inverse hn hz A v
    simp only [value_zero hn hz h,zero_div,sum_const_zero] at he
    exact_mod_cast (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

#print axioms check_iff
end Fuglede.Exact

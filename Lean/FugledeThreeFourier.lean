import FugledeThree
import FugledeCyclic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-! Fourier input to the marginal and rank obstructions. -/

open Finset
namespace Fuglede.Three

variable {p q r Q : ℕ} {ξ η ρ : ℂ} {U V : Type*} [Fintype U] [Fintype V]

/-- Fourier inversion in one digit, in a form that only requires
nonconstant frequencies to vanish. -/
theorem digit_constant (hp : 0 < p) (hξ : IsPrimitiveRoot ξ p)
    (F : Fin p → ℂ)
    (hf : ∀ a, a < p → a ≠ 0 → ∑ i, F i * (ξ^a)^i.val = 0) :
    ∀ i j, F i = F j := by
  have inv (i : Fin p) : (p:ℂ) * F i =
      ∑ a ∈ range p, (∑ k, F k * (ξ^a)^k.val) / (ξ^i.val)^a := by
    rw [← Cyclic.filter_fourier hp hξ Fin.val F i.val]
    have he : (univ.filter fun k : Fin p => k.val % p = i.val % p) = {i} := by
      ext k
      simp only [mem_filter,mem_univ,true_and,mem_singleton,Nat.mod_eq_of_lt k.isLt,
        Nat.mod_eq_of_lt i.isLt,Fin.ext_iff]
    rw [he,sum_singleton]
  intro i j
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R:=ℂ) |>.mpr hp.ne')
  rw [inv,inv]
  apply sum_congr rfl
  intro a ha
  by_cases hz : a = 0
  · simp [hz]
  · rw [hf a (mem_range.mp ha) hz,zero_div,zero_div]

/-- A two-digit transform with no full-support coefficient. -/
def NoMixed (ξ η : ℂ) (C : Fin p → Fin q → ℕ) : Prop :=
  ∀ a b : ℕ, a < p → a ≠ 0 → b < q → b ≠ 0 →
    ∑ i, (∑ j, (C i j : ℂ) * (η^b)^j.val) * (ξ^a)^i.val = 0

theorem box_of_fourier (hp : 0 < p) (hq : 0 < q)
    (hξ : IsPrimitiveRoot ξ p) (hη : IsPrimitiveRoot η q)
    (C : Fin p → Fin q → ℕ) (h : NoMixed ξ η C) : Box C := by
  intro i k j l
  have hz (b : ℕ) (hb : b < q) (hb' : b ≠ 0) :
      ∑ t, ((C i t : ℂ) - C k t) * (η^b)^t.val = 0 := by
    simp only [sub_mul,sum_sub_distrib]
    apply sub_eq_zero.mpr
    exact digit_constant hp hξ (fun u => ∑ t, (C u t : ℂ) * (η^b)^t.val)
      (fun a ha ha' => h a b ha ha' hb hb') i k
  have hh := digit_constant hq hη (fun t => (C i t : ℂ) - C k t) hz j l
  have he : (C i j : ℂ) + C k l = C i l + C k j := by
    linear_combination hh
  exact_mod_cast he

/-- Incompatibility at the Fourier level of the last digits.
No integrality or congruence conditions on marginals are assumed. -/
theorem incompatible_fourier (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : Nat.Coprime p q) (hqr : Nat.Coprime q r) (hnr : ¬q ∣ r)
    (hQ : q ∣ Q) (hn : ¬p ∣ Q) (hsmall : Q ≤ p*q)
    (hξ : IsPrimitiveRoot ξ p) (hη : IsPrimitiveRoot η q) (hρ : IsPrimitiveRoot ρ r)
    (C : Fin Q → U → V → Fin p → Fin q → ℕ)
    (M : Fin r → U → Fin p → ℕ)
    (hcount : ∀ t, ∑ u, ∑ i, ∑ v, ∑ j, C t u v i j = r)
    (hsize : ∀ z, ∑ u, ∑ i, M z u i = Q)
    (hmarg : ∀ u i, (∑ z, M z u i) = ∑ t, ∑ v, ∑ j, C t u v i j)
    (hpqzero : ∀ t u v, NoMixed ξ η (C t u v)) :
    ¬ ∀ u, NoMixed ρ ξ (fun z i => M z u i) := by
  intro hprzero
  refine incompatible hp hq hr hpq hqr hnr hQ hn hsmall C M ?_ hcount hsize hmarg ?_
  · exact fun t u v => box_of_fourier hp hq hξ hη _ (hpqzero t u v)
  · exact fun z w u i j => box_of_fourier hr hp hρ hξ _ (hprzero u) z w i j

#print axioms box_of_fourier
#print axioms incompatible_fourier





open Polynomial

/-- A vanishing sum of powers of any q-primary root has q-divisible
length. The root is not assumed primitive. -/
theorem primary_length {b : ℕ} (hq : q.Prime) (hz : ξ^(q^b) = 1)
    (L : Fin r → ℕ) (h0 : ∑ i, ξ^(L i) = 0) : q ∣ r := by
  obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow hq).mp (orderOf_dvd_of_pow_eq_one hz)
  have hi := IsPrimitiveRoot.orderOf ξ
  have hpos : 0 < orderOf ξ := by rw [he]; exact pow_pos hq.pos _
  cases e with
  | zero =>
    rw [he,pow_zero] at hi
    have h1 := hi.pow_eq_one
    rw [pow_one] at h1
    simp [h1] at h0
    exact h0 ▸ dvd_zero _
  | succ e =>
    let : Fact q.Prime := ⟨hq⟩
    let F : ℤ[X] := ∑ i, X^(L i)
    have hd : cyclotomic (orderOf ξ) ℤ ∣ F := by
      rw [cyclotomic_eq_minpoly hi hpos]
      apply minpoly.isIntegrallyClosed_dvd (hi.isIntegral hpos)
      simpa [F] using h0
    rw [he] at hd
    have hh := map_dvd (evalRingHom (1:ℤ)) hd
    have hv : evalRingHom (1:ℤ) (cyclotomic (q^(e+1)) ℤ) = (q:ℤ) :=
      eval_one_cyclotomic_prime_pow e
    have hf : evalRingHom (1:ℤ) F = (r:ℤ) := by simp [F]
    rw [hv,hf] at hh
    exact_mod_cast hh

/-- An orthogonality sum of length prime to q prevents a constant
column residue when the corresponding reduced row order is q-primary. -/
theorem column_varies {b d : ℕ} (hq : q.Prime) (hr : ¬q ∣ r)
    (hn : 0 < r) (hd : d ≠ 0) (hz : ξ^(d*q^b) = 1)
    (B : Fin r → ℕ) (hs : ∑ j, ξ^(B j) = 0) :
    ∃ i j, B i % d ≠ B j % d := by
  by_contra! h
  let i : Fin r := ⟨0,hn⟩
  have he (j) : ξ^(B j) = ξ^(B i % d) * (ξ^d)^(B j / d) := by
    rw [h i j,← pow_mul,← pow_add,Nat.mod_add_div]
  simp_rw [he] at hs
  rw [← mul_sum] at hs
  have hne : ξ ≠ 0 := by
    intro he'
    have hnz := Nat.mul_pos (Nat.pos_of_ne_zero hd) (pow_pos hq.pos b)
    simp [he',hnz.ne'] at hz
  apply hr
  apply primary_length (b := b) (ξ := ξ^d) hq (by rw [← pow_mul,hz]) (fun j => B j / d)
  exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ hne)

#print axioms primary_length
#print axioms column_varies



open Cyclic

/-- This local bound starts from ordinary unnormalised cyclic row sums.
Use p^h for the first nonconstant p-prefix, p^l for its opposite cut,
and R for any coordinate on which all rows agree. -/
theorem cyclic_capacity {N h l b R : ℕ} {X : Type*} [Fintype X]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpr : p < r) (hqr : ¬q ∣ r)
    (hn : 0 < N) (he : N = R*p^h*q^b*p^l)
    (hR : Nat.Coprime R p) (hz : IsPrimitiveRoot ξ N)
    (A : X → ℕ) (B : Fin r → ℕ) (hA : ∀ i, A i < N)
    (hs : rows ξ A B) (hc : ∀ i j, A i % R = A j % R)
    (f : X → Fin p) (hf : ∀ i j, f i = f j ↔ A i % p^h = A j % p^h)
    (hv : ∃ i j, f i ≠ f j) : Fintype.card X < r := by
  classical
  have nz : ξ ≠ 0 := hz.ne_zero hn.ne'
  obtain ⟨i₀,j₀,h₀⟩ := hv
  have nx : (Fintype.card X:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩).ne'
  let V := Matrix.of fun j i => ((ξ^A i)^B j)⁻¹ / (r:ℂ)
  refine strict_capacity hr hpr ⟨f,fourier ξ A B,V,?_,?_,⟨i₀,j₀,h₀⟩,?_⟩
  · intro i j
    simp [fourier,V,← mul_div_assoc,nz]
  · intro i j hij
    simp only [fourier,V,Matrix.of_apply,← mul_div_assoc,← div_eq_mul_inv,← sum_div]
    rw [hs i j hij,zero_div]
  · intro i j hij hsame
    let z := ξ^A i / ξ^A j
    have hzero : ∑ y, z^(B y) = 0 := by
      simpa [z,div_pow] using hs i j hij
    have hred : A i ≡ A j [MOD R*p^h] := by
      apply (Nat.modEq_and_modEq_iff_modEq_mul (hR.pow_right h)).mp
      exact ⟨hc i j,(hf i j).mp hsame⟩
    have hpow : z^(p^l*q^b) = 1 := by
      let w := ξ^(p^l*q^b)
      have hw : w^(R*p^h) = 1 := by
        unfold w
        rw [← pow_mul,show p^l*q^b*(R*p^h) = N by rw [he]; ring,hz.pow_eq_one]
      have hw' : w^(A i) = w^(A j) := by
        rw [pow_eq_pow_mod (A i) hw,pow_eq_pow_mod (A j) hw,
          show A i % (R*p^h) = A j % (R*p^h) from hred]
      unfold z
      rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ nz)),
        ← pow_mul,← pow_mul,mul_comm (A i),mul_comm (A j),pow_mul ξ (p^l*q^b),pow_mul ξ (p^l*q^b)]
      exact hw'
    obtain ⟨y,w,hyw⟩ := column_varies hq hqr hr.pos (pow_ne_zero _ hp.ne_zero) hpow B hzero
    let s := fibre B (p^l) (B y)
    have hs₀ : 0 < s.card := card_pos.mpr ⟨y,by simp [s,fibre]⟩
    have hs₁ : s.card < r := by
      refine lt_of_lt_of_eq ?_ ((card_univ : (univ : Finset (Fin r)).card = _).trans (Fintype.card_fin r))
      exact card_lt_card (ssubset_iff_of_subset (filter_subset _ _ ) |>.mpr
        ⟨w,mem_univ _,by simp [hyw.symm]⟩)
    refine ⟨s,hs₀,hs₁,?_⟩
    intro u v huv
    have hcut := opposite_sum hn hz hA hs hp he
      (dvd_mul_of_dvd_left (dvd_mul_left _ R) (q^b)) (mt (hf u v).mpr huv) (B y)
    simp only [fourier,back,V,Matrix.of_apply,← mul_div_assoc,← sum_div] at hcut ⊢
    exact div_eq_zero_iff.mpr (Or.inl ((div_eq_zero_iff.mp hcut).resolve_right nx))

#print axioms cyclic_capacity


/-- A first split is coded by one actual base-p digit. -/
theorem first_digit {a : ℕ} {X : Type*} (hp : 0 < p) (A : X → ℕ)
    (hv : ∃ x y, A x % p^a ≠ A y % p^a) :
    ∃ (h : ℕ) (f : X → Fin p), h ≤ a ∧
      (∀ i j, f i = f j ↔ A i % p^h = A j % p^h) ∧ ∃ i j, f i ≠ f j := by
  classical
  let P := fun n : ℕ => ∃ x y, A x % p^n ≠ A y % p^n
  have hex : ∃ n, P n := ⟨a,hv⟩
  have hle := Nat.find_min' hex (show P a from hv)
  obtain ⟨x,y,hxy⟩ := Nat.find_spec hex
  have hn : Nat.find hex ≠ 0 := by intro hz; simp [hz,Nat.mod_one] at hxy
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hold (i j) : A i % p^k = A j % p^k := by
    by_contra h
    exact Nat.find_min hex (by omega : k < Nat.find hex) ⟨i,j,h⟩
  let f := fun i => (⟨A i / p^k % p,Nat.mod_lt _ hp⟩ : Fin p)
  have hf (i j) : f i = f j ↔ A i % p^(k+1) = A j % p^(k+1) := by
    rw [pow_succ,Fin.ext_iff]
    change A i / p^k % p = A j / p^k % p ↔ _
    constructor
    · intro h
      rw [Nat.mod_mul,Nat.mod_mul (x := A j),hold i j,h]
    · intro h
      rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,h]
  rw [hk] at hxy hle
  exact ⟨k+1,f,hle,hf,x,y,mt (hf x y).mp hxy⟩

/-- The strict bound, without an assumed digit or any restricted sums.
B is an arbitrary list of r points, possibly with repetitions. -/
theorem local_prime_capacity {N a b R : ℕ} {X : Type*} [Fintype X]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpr : p < r) (hqr : ¬q ∣ r)
    (hn : 0 < N) (he : N = R*p^a*q^b)
    (hR : Nat.Coprime R p) (hz : IsPrimitiveRoot ξ N)
    (A : X → ℕ) (B : Fin r → ℕ) (hA : ∀ i, A i < N)
    (hs : rows ξ A B) (hc : ∀ i j, A i % R = A j % R) :
    Fintype.card X < r := by
  by_cases hv : 1 < Fintype.card X
  · obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp hv
    have hne : A i % p^a ≠ A j % p^a := by
      intro heq
      have hred : A i ≡ A j [MOD R*p^a] :=
        (Nat.modEq_and_modEq_iff_modEq_mul (hR.pow_right a)).mp ⟨hc i j,heq⟩
      have hpow : (ξ^A i / ξ^A j)^(q^b) = 1 := by
        have hw : (ξ^(q^b))^(R*p^a) = 1 := by
          rw [← pow_mul,mul_comm,← he,hz.pow_eq_one]
        rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ (hz.ne_zero hn.ne'))),
          ← pow_mul,← pow_mul,mul_comm (A i),mul_comm (A j),
          pow_mul ξ (q^b),pow_mul ξ (q^b),
          pow_eq_pow_mod (A i) hw,pow_eq_pow_mod (A j) hw,
          show A i % (R*p^a) = A j % (R*p^a) from hred]
      exact hqr (primary_length hq hpow B (by simpa only [div_pow] using hs i j hij))
    obtain ⟨h,f,hle,hf,hv'⟩ := first_digit hp.pos A (a := a) ⟨i,j,hne⟩
    have hd : N = R*p^h*q^b*p^(a-h) := by
      calc
        _ = R*(p^h*p^(a-h))*q^b := by rw [←pow_add,Nat.add_sub_of_le hle,he]
        _ = _ := by ring
    exact cyclic_capacity hp hq hr hpr hqr hn hd hR hz A B hA hs hc f hf hv'
  exact (le_of_not_gt hv).trans_lt hr.one_lt

#print axioms local_prime_capacity

end Fuglede.Three


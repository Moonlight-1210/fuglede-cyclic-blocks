import FugledeThreePower
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-! Modular sibling counts for arbitrary prime-power spectra. -/
open Finset Polynomial Fuglede.Cyclic
namespace Fuglede.Three

variable {Y : Type*} [Fintype Y] {N p r k j a u s : ℕ} {ξ : ℂ}

noncomputable def bucket (p d t : ℕ) : (ZMod p)[X] →ₗ[ZMod p] ZMod p :=
  lsum fun n => if n % d = t % d then LinearMap.id else 0

theorem bucket_monomial (p d t n : ℕ) (v : ZMod p) :
    bucket p d t (monomial n v) = if n % d = t % d then v else 0 := by
  unfold bucket
  rw [lsum_apply,Polynomial.sum_monomial_index]
  · split <;> simp
  · simp

theorem bucket_period (p d t : ℕ) (P : (ZMod p)[X]) :
    bucket p d t ((X^d-1)*P) = 0 := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add,map_add,hf,hg,zero_add]
  | monomial n v =>
    rw [sub_mul,one_mul,X_pow_mul_monomial,map_sub,bucket_monomial,bucket_monomial,
      Nat.add_mod_right,sub_self]

theorem bucket_mask (p d t k : ℕ) (F : Y → ℕ) :
    bucket p d (t+k) (X^k * ∑ y, X^(F y)) = ((fibre F d t).card : ZMod p) := by
  have he (y) : bucket p d (t+k) ((X:(ZMod p)[X])^k * X^(F y)) =
      if F y % d = t % d then 1 else 0 := by
    rw [←pow_add,add_comm k,←one_mul (X^(F y+k)),←map_one C,
      C_mul_X_pow_eq_monomial,bucket_monomial]
    have hm : (F y+k)%d = (t+k)%d ↔ F y % d = t % d :=
      ⟨Nat.ModEq.add_right_cancel' k,Nat.ModEq.add_right k⟩
    simp only [hm]
  simp only [Finset.mul_sum,map_sum,he,fibre]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem sibling_mod (hr : r.Prime) (F : Y → ℕ)
    (hd : cyclotomic (r^(k+1)) (ZMod p) ∣ ∑ y, X^(F y)) :
    ∀ u v : ℕ, u % r^k = v % r^k →
      (fibre F (r^(k+1)) u).card ≡ (fibre F (r^(k+1)) v).card [MOD p] := by
  let : Fact r.Prime := ⟨hr⟩
  let M : (ZMod p)[X] := ∑ y, X^(F y)
  let d := r^(k+1)
  have step (t : ℕ) :
      (fibre F d t).card ≡ (fibre F d (t+r^k)).card [MOD p] := by
    have hmult : (X^d-1) ∣ (X^(r^k)-1)*M := by
      obtain ⟨L,hL⟩ := hd
      refine ⟨L,?_⟩
      unfold d M
      rw [hL,← cyclotomic_prime_pow_mul_X_pow_sub_one (ZMod p) r k]
      ring
    obtain ⟨L,hL⟩ := hmult
    have hh := congrArg (bucket p d (t+r^k)) hL
    rw [bucket_period,sub_mul,one_mul,map_sub,sub_eq_zero] at hh
    rw [← ZMod.natCast_eq_natCast_iff]
    have h0 := bucket_mask p d (t+r^k) 0 F
    rw [pow_zero,one_mul,add_zero] at h0
    exact (bucket_mask p d t (r^k) F).symm.trans (hh.trans h0)
  have shift (t m : ℕ) :
      (fibre F d t).card ≡ (fibre F d (t+r^k*m)).card [MOD p] := by
    induction m with
    | zero => simp [Nat.ModEq]
    | succ m ih =>
      rw [Nat.mul_succ,←add_assoc]
      exact ih.trans (step _)
  have back (t : ℕ) :
      (fibre F d (t % r^k)).card ≡ (fibre F d t).card [MOD p] := by
    simpa only [Nat.mod_add_div] using shift (t % r^k) (t / r^k)
  intro u v h
  have hu := back u
  rw [h] at hu
  exact hu.symm.trans (back v)

#print axioms sibling_mod



/-- Reduction in characteristic p of a mixed p,r zero forgets the
complete p-primary part of its order. -/
theorem erase_order (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hz : IsPrimitiveRoot ξ (p^j * r^(k+1))) (F : Y → ℕ)
    (h0 : (∑ y, ξ^(F y)) = 0) :
    cyclotomic (r^(k+1)) (ZMod p) ∣ ∑ y, X^(F y) := by
  let : Fact p.Prime := ⟨hp⟩
  have hm := Nat.mul_pos (pow_pos hp.pos j) (pow_pos hr.pos (k+1))
  have hd : cyclotomic (p^j * r^(k+1)) ℤ ∣ ∑ y, X^(F y) := by
    rw [cyclotomic_eq_minpoly hz hm]
    apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral hm)
    simpa using h0
  have hh := Polynomial.map_dvd (Int.castRingHom (ZMod p)) hd
  simp only [map_cyclotomic_int,Polynomial.map_sum,Polynomial.map_pow,Polynomial.map_X] at hh
  cases j with
  | zero => simpa only [pow_zero,one_mul] using hh
  | succ j =>
    have hnd := hp.coprime_iff_not_dvd.mp
      (((Nat.coprime_primes hp hr).mpr hpr).pow_right (k+1))
    rw [cyclotomic_mul_prime_pow_eq (ZMod p) hnd (Nat.succ_pos _)] at hh
    refine dvd_trans (dvd_pow_self _ ?_) hh
    exact (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self j))).ne'

/-- If two rows first split at r-digit s, their ratio has r-component
of order r^(a-s), irrespective of the p-component. -/
theorem split_order (hp : p.Prime) (hr : r.Prime)
    (hn : 0 < N) (he : N = p^u*r^a) (hz : IsPrimitiveRoot ξ N)
    {x y : ℕ} (ha : a = s+(k+1)) (hl : x % r^s = y % r^s)
    (hu : x % r^(s+1) ≠ y % r^(s+1)) :
    ∃ j, IsPrimitiveRoot (ξ^x / ξ^y) (p^j*r^(k+1)) := by
  let z := ξ^x / ξ^y
  have hd : orderOf z ∣ p^u * r^(k+1) := by
    apply orderOf_dvd_of_pow_eq_one
    apply (diff_unity hn hz (pow_pos hr.pos s) _ _ _).mpr hl
    rw [he,ha,pow_add]
    ring
  have hnd : ¬ orderOf z ∣ p^u * r^k := by
    intro h
    have he' : N = p^u * r^k * r^(s+1) := by
      rw [he,ha,pow_add,pow_succ,pow_succ]
      ring
    exact hu ((diff_unity hn hz (pow_pos hr.pos _) he' _ _).mp (orderOf_dvd_iff_pow_eq_one.mp h))
  obtain ⟨d,e,hd,he,hde⟩ := Nat.dvd_mul.mp hd
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  obtain ⟨m,hm,rfl⟩ := (Nat.dvd_prime_pow hr).mp he
  have hm' : m = k+1 := by
    by_contra h
    exact hnd (hde ▸ Nat.mul_dvd_mul (pow_dvd_pow p hj) (pow_dvd_pow r (by omega : m ≤ k)))
  subst m
  exact ⟨j,IsPrimitiveRoot.iff_orderOf.mpr hde.symm⟩

#print axioms erase_order
#print axioms split_order


variable {e H : ℕ} {I : Type*} [Fintype I]

/-- Projection preserves all row zeros, with the same column list
rather than a chosen enumeration of reduced residues. -/
theorem projected_centres {K : ℕ} (hn : 0 < N) (he : N = H*K)
    (ho : Odd H) (hc : H.Coprime K)
    (hm : Fintype.card I = r^e) (hr : r.Prime) (hd : r^e ∣ K)
    (A : I → ℕ) (hA : ∀ i, A i < N) (F : Fin (r^e) → ℕ)
    (hs : rows (Fuglede.Digits.standard N) A F) :
    rows (Fuglede.Digits.standard K) (fun i => A i % K) F := by
  classical
  have hk : 0 < K := Nat.pos_of_ne_zero (by intro e; simp [he,e] at hn)
  have hξ : IsPrimitiveRoot (Fuglede.Digits.standard K) K :=
    Complex.isPrimitiveRoot_exp _ hk.ne'
  let J := Fintype.equivFinOfCardEq hm
  have hrow : rows (Fuglede.Digits.standard N) (fun i => A (J.symm i)) F :=
    fun i k hi => hs _ _ (fun e => hi (J.symm.injective e))
  have hcard : H.Coprime (Fintype.card (Fin (r^e))) := by
    rw [Fintype.card_fin]
    exact hc.of_dvd_right hd
  have hpj := Fuglede.Digits.odd_project hn he ho hc hcard (fun i => hA (J.symm i)) hrow
    (by rw [Fintype.card_fin]; exact (pow_pos hr.pos e).ne')
  intro i j hij
  have hx := hpj (J i) (J j) (fun e => hij (J.injective e))
  have eq (v y : ℕ) :
      ((Fuglede.Digits.standard K)^v)^y = ((Fuglede.Digits.standard K)^v)^(y%K) := by
    apply pow_eq_pow_mod
    rw [←pow_mul,mul_comm,pow_mul,hξ.pow_eq_one,one_pow]
  simp only [Equiv.symm_apply_apply] at hx
  refine Eq.trans (Fintype.sum_congr _ _ ?_) hx
  intro y
  rw [eq (A i % K) (F y),eq (A j % K) (F y)]

omit [Fintype I] in
theorem other_prime_injective (hp : p.Prime) (hm : ¬ p ∣ r^e)
    (hn : 0 < N) (he : N = p^u*r^a) (hr : r.Prime) (hz : IsPrimitiveRoot ξ N)
    (A : I → ℕ) (F : Fin (r^e) → ℕ) (hs : rows ξ A F) :
    Function.Injective (fun i => A i % r^a) := by
  intro i j hij
  by_contra h
  have h0 := hs i j h
  simp only [←div_pow] at h0
  have ht := (diff_unity hn hz (pow_pos hr.pos _) he (A i) (A j)).mpr hij
  exact hm (primary_length hp ht F h0)

theorem forced_layer (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hn : 0 < N) (he : N = p^u*r^a) (hz : IsPrimitiveRoot ξ N)
    {x y : ℕ} (F : Y → ℕ) (h0 : ZeroPair ξ F x y)
    (ha : a = s+(k+1)) (hl : x % r^s = y % r^s)
    (hu : x % r^(s+1) ≠ y % r^(s+1)) :
    ∀ v w, v % r^k = w % r^k →
      (fibre F (r^(k+1)) v).card ≡ (fibre F (r^(k+1)) w).card [MOD p] := by
  obtain ⟨j,hj⟩ := split_order hp hr hn he hz ha hl hu
  exact sibling_mod hr F (erase_order hp hr hpr hj F (by simpa only [div_pow,ZeroPair] using h0))

#print axioms projected_centres
#print axioms forced_layer
end Fuglede.Three

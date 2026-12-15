import FugledeRank
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Character cancellation along opposite cuts of a cyclic Fourier matrix. -/
open Finset Matrix Polynomial
namespace Fuglede.Cyclic

variable {N D p h l : ℕ} {ζ : ℂ} {Y : Type*} [Fintype Y]

/-- A divisor of D p^l not containing p^h already divides D if p^h divides D. -/
theorem truncate {b : ℕ} (hp : p.Prime) (hD : p^h ∣ D)
    (hb : b ∣ D*p^l) (hn : ¬ p^h ∣ b) : b ∣ D := by
  induction l with
  | zero => simpa using hb
  | succ l ih =>
    rw [pow_succ, ← mul_assoc] at hb
    apply ih
    obtain ⟨t,ht⟩ := hb
    have ht' : p ∣ t := by
      by_contra he
      apply hn
      apply ((hp.coprime_iff_not_dvd.mpr he).pow_left h).dvd_of_dvd_mul_right
      rw [← ht]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hD _) _
    obtain ⟨u,hu⟩ := ht'
    rw [hu,mul_comm p u,← mul_assoc] at ht
    exact ⟨u,Nat.eq_of_mul_eq_mul_right hp.pos ht⟩

theorem shift_gcd (hp : p.Prime) (hN : N = D*p^l) (hD : p^h ∣ D)
    {c : ℕ} (hc : ¬ p^h ∣ c) (t : ℕ) :
    N.gcd (c + D*t) = N.gcd c := by
  have eq (x : ℕ) (hx : ¬ p^h ∣ x) : N.gcd x = D.gcd x := by
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
      apply truncate (l:=l) hp hD
      · rw [← hN]
        exact Nat.gcd_dvd_left _ _
      · exact fun h => hx (dvd_trans h (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (hN ▸ dvd_mul_right D _))
        (Nat.gcd_dvd_right _ _)
  rw [eq c hc, eq _ (mt (Nat.dvd_add_left (dvd_mul_of_dvd_left hD t)).mp hc),
      mul_comm D t, Nat.gcd_add_mul_right_right]

/-- Transport the zero through the common rational minimal polynomial.
The character list can have multiplicities. -/
theorem transport (hN : 0 < N) (hz : IsPrimitiveRoot ζ N) (B : Y → ℕ)
    {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) (hg : N.gcd d = N.gcd c)
    (hh : ∑ y, (ζ^c)^(B y) = 0) : ∑ y, (ζ^d)^(B y) = 0 := by
  let f : ℚ[X] := ∑ y, X ^ (B y)
  have ev (z : ℂ) : aeval z f = ∑ y, z^(B y) := by simp [f]
  have hk : 0 < N / N.gcd c :=
    Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hN)
  have hprim (e : ℕ) (he : e ≠ 0) : IsPrimitiveRoot (ζ^e) (N / N.gcd e) := by
    simpa only [orderOf_pow' ζ he, ← hz.eq_orderOf] using IsPrimitiveRoot.orderOf (ζ^e)
  have hd' := hprim d hd
  rw [hg] at hd'
  rw [← ev, ← minpoly.dvd_iff, ← cyclotomic_eq_minpoly_rat hd' hk,
    cyclotomic_eq_minpoly_rat (hprim c hc) hk, minpoly.dvd_iff, ev, hh]

/-- Fourier projector onto a residue class in a list. -/
theorem filter_fourier {d : ℕ} (hd : 0 < d) (hz : IsPrimitiveRoot ζ d)
    (B : Y → ℕ) (f : Y → ℂ) (v : ℕ) :
    (d:ℂ) * (∑ y ∈ univ.filter (fun y => B y % d = v % d), f y) =
    ∑ t ∈ range d, (∑ y, f y * (ζ^t)^(B y)) / (ζ^v)^t := by
  have nz := hz.ne_zero hd.ne'
  rw [sum_filter, mul_sum]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [sum_comm]
  simp only [← div_eq_mul_inv]
  refine Fintype.sum_congr _ _ ?_
  intro y
  have he (t : ℕ) : f y * (ζ^t)^(B y) / (ζ^v)^t =
      f y * (ζ^(B y)/ζ^v)^t := by
    rw [div_pow,← pow_mul, mul_comm t, pow_mul, mul_div_assoc]
  simp_rw [he]
  rw [← mul_sum]
  have hi : ζ^(B y)/ζ^v = 1 ↔ B y % d = v % d := by
    rw [div_eq_one_iff_eq (pow_ne_zero _ nz),pow_eq_pow_mod (B y) hz.pow_eq_one,
      pow_eq_pow_mod v hz.pow_eq_one]
    exact ⟨fun he => hz.pow_inj (Nat.mod_lt _ hd) (Nat.mod_lt _ hd) he, congrArg _⟩
  split
  next h => simp [hi.mpr h, mul_comm]
  next h =>
    have h1 (a : ℕ) : (ζ^a)^d = 1 := by
      rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    rw [geom_sum_eq (mt hi.mp h),div_pow,h1,h1]
    simp

theorem restricted (hn : 0 < N) (hz : IsPrimitiveRoot ζ N) (B : Y → ℕ)
    (hp : p.Prime) (hN : N = D*p^l) (hD : p^h ∣ D)
    {c : ℕ} (hc : ¬ p^h ∣ c) (hh : ∑ y, (ζ^c)^(B y) = 0) (v : ℕ) :
    ∑ y ∈ univ.filter (fun y => B y % p^l = v % p^l), (ζ^c)^(B y) = 0 := by
  have hd := pow_pos hp.pos l
  have hcn : c ≠ 0 := fun h' => hc (h' ▸ dvd_zero _)
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R:=ℂ) |>.mpr hd.ne')
  rw [filter_fourier hd (hz.pow hn hN),mul_zero]
  apply sum_eq_zero
  intro t _
  have hzero := transport hn hz B hcn (by omega : c + D*t ≠ 0)
    (shift_gcd hp hN hD hc t) hh
  simp only [pow_add,pow_mul ζ D t,mul_pow] at hzero
  rw [hzero,zero_div]

#print axioms restricted

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- We index the two lists with independent finite types of equal size.
The forward matrix is the unnormalised Fourier minor. -/
def fourier (ζ : ℂ) (A : X → ℕ) (B : Y → ℕ) : Matrix X Y ℂ :=
  Matrix.of fun i j => (ζ^A i)^B j

noncomputable def back (ζ : ℂ) (A : X → ℕ) (B : Y → ℕ) : Matrix Y X ℂ :=
  Matrix.of fun j i => ((ζ^A i)^B j)⁻¹ / Fintype.card X

def rows (ζ : ℂ) (A : X → ℕ) (B : Y → ℕ) : Prop :=
  ∀ i j, i ≠ j → ∑ y, (ζ^A i)^B y / (ζ^A j)^B y = 0

def fibre (A : X → ℕ) (d u : ℕ) := univ.filter fun i => A i % d = u % d

omit [DecidableEq X] in
theorem opposite_sum (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    {A : X → ℕ} {B : Y → ℕ} (hA : ∀ i, A i < N) (hr : rows ζ A B)
    (hp : p.Prime) (hN : N = D*p^l) (hD : p^h ∣ D)
    {i j : X} (hij : A i % p^h ≠ A j % p^h) (v : ℕ) :
    ∑ y ∈ fibre B (p^l) v, fourier ζ A B i y * back ζ A B y j = 0 := by
  let c := A i + N - A j
  have hc : c + A j = A i + N := Nat.sub_add_cancel (by have := hA j; omega)
  have hc' : ¬ p^h ∣ c := by
    intro he
    have h1 : p^h ∣ N := hN ▸ dvd_mul_of_dvd_left hD _
    have hm := (Nat.modEq_zero_iff_dvd.mpr he).add_right (A j)
    rw [hc,zero_add] at hm
    have ht := (Nat.modEq_zero_iff_dvd.mpr h1).add_left (A i)
    rw [add_zero] at ht
    exact hij (ht.symm.trans hm)
  have eq (y : Y) : (ζ^A i)^B y / (ζ^A j)^B y = (ζ^c)^B y := by
    rw [← div_pow,show ζ^A i / ζ^A j = ζ^c from
      (div_eq_iff (pow_ne_zero _ (hz.ne_zero hn.ne'))).mpr (by
        rw [← pow_add, hc, pow_add, hz.pow_eq_one, mul_one])]
  have hr' := hr i j (by intro e; exact hij (by rw [e]))
  simp_rw [eq] at hr'
  have ht := restricted hn hz B hp hN hD hc' hr' v
  simp only [fourier,back,Matrix.of_apply,← mul_div_assoc, ← div_eq_mul_inv,eq]
  simp only [div_eq_mul_inv, ← sum_mul]
  change (∑ y ∈ fibre B (p^l) v, (ζ^c)^B y) * _ = _
  rw [show ∑ y ∈ fibre B (p^l) v, (ζ^c)^B y = 0 from ht,zero_mul]

variable [DecidableEq Y]

theorem inverses (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    {A : X → ℕ} {B : Y → ℕ} (hr : rows ζ A B) (e : X ≃ Y)
    (hm : Fintype.card X ≠ 0) :
    back ζ A B * fourier ζ A B = 1 := by
  rw [← Matrix.mul_eq_one_comm_of_equiv e]
  ext i j
  simp only [Matrix.mul_apply,fourier,back,Matrix.of_apply,Matrix.one_apply,
    ← mul_div_assoc,← div_eq_mul_inv]
  split
  next he =>
    subst j
    have hnz (y : Y) : (ζ^A i)^B y ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (hz.ne_zero hn.ne'))
    simp only [div_self (hnz _),sum_const,card_univ,← Fintype.card_congr e,nsmul_eq_mul]
    rw [← mul_div_assoc,mul_one,div_self (Nat.cast_ne_zero.mpr hm)]
  next he =>
    have he' := hr i j he
    simp only [div_eq_mul_inv,← sum_mul] at he' ⊢
    rw [he',zero_mul]

/-- Crossed divisibility with *only* cyclic row orthogonality, no local
orthogonality or coefficient-comparison premises. -/
theorem spectral_crossed (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    {A : X → ℕ} {B : Y → ℕ} (hA : ∀ i, A i < N) (hr : rows ζ A B)
    (e : X ≃ Y) (hm : Fintype.card X ≠ 0)
    (hp : p.Prime) (hN : N = D*p^l) (hD : p^h ∣ D) (u v : ℕ) :
    Fintype.card X ∣ (fibre A (p^h) u).card * (fibre B (p^l) v).card := by
  apply crossed_ranks _ _ (inverses hn hz hr e hm) _ hm
  · intro i y
    have hnz : (ζ^A i)^B y ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (hz.ne_zero hn.ne'))
    simp only [fourier,back,Matrix.of_apply,← mul_div_assoc,mul_inv_cancel₀ hnz,one_div]
  · intro i hi j hj
    apply opposite_sum hn hz hA hr hp hN hD _ v
    have hi' := (mem_filter.mp hi).2
    intro hh
    exact hj (mem_filter.mpr ⟨mem_univ _,hh.symm.trans hi'⟩)

#print axioms spectral_crossed
end Fuglede.Cyclic

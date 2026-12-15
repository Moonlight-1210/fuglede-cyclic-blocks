import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset Matrix
namespace Fuglede


variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Algebraic trace integrality. Orthogonality is not needed for this step. -/
theorem trace_nat (P : Matrix X X K) (h : P*P = P) :
    ∃ d : ℕ, P.trace = (d : K) := by
  have he : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul,h]
  refine ⟨Module.finrank K (LinearMap.range P.toLin'), ?_⟩
  rw [← P.trace_toLin'_eq]
  exact ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he).trace

/-- The opposite subfamilies of the two bases have integral product of
relative ranks if one restricted cross sum vanishes in the required corner. -/
theorem crossed_ranks (U : Matrix X Y K) (V : Matrix Y X K)
    (hVU : V * U = 1) (m : ℕ) (hm : m ≠ 0)
    (hflat : ∀ x y, U x y * V y x = (m:K)⁻¹)
    (s : Finset X) (t : Finset Y)
    (hs : ∀ i ∈ s, ∀ j ∉ s, ∑ y ∈ t, U i y * V y j = 0) :
    m ∣ s.card * t.card := by
  let P := diagonal fun x => if x ∈ s then (1:K) else 0
  let R := diagonal fun y => if y ∈ t then (1:K) else 0
  let Q := U * R * V
  have hr : R * R = R := by
    unfold R
    rw [diagonal_mul_diagonal]
    congr 1
    funext y
    split <;> simp
  have hq : Q*Q = Q := by
    unfold Q
    rw [Matrix.mul_assoc,← Matrix.mul_assoc V,← Matrix.mul_assoc V,hVU,
        Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc U R,hr]
  have hentry : ∀ i j, Q i j = ∑ y ∈ t, U i y * V y j := by
    intro i j
    unfold Q R
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [sum_ite_mem,univ_inter]
  have hpq : P*Q*P = P*Q := by
    ext i j
    unfold P
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,hentry]
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · simp [hj]
      · simp [hs i hi j hj]
    · simp [hi]
  have hh : (P*Q)*(P*Q) = P*Q := by
    rw [← Matrix.mul_assoc,hpq,Matrix.mul_assoc,hq]
  obtain ⟨d,hd⟩ := trace_nat (P*Q) hh
  have hd' : (s.card:K) * ((t.card:K)*(m:K)⁻¹) = d := by
    unfold P at hd
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,hentry,
      hflat, sum_const,nsmul_eq_mul,ite_mul,one_mul,zero_mul] at hd
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul] at hd
    exact hd
  refine ⟨d, ?_⟩
  have hmn : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hdet : (s.card:K) * t.card = m * (d:K) := by
    rw [← hd']
    field_simp
  exact_mod_cast hdet

theorem axis_obstruction (U : Matrix X Y K) (V : Matrix Y X K)
    (hVU : V * U = 1) (m p : ℕ) (hm : 0 < m)
    (hflat : ∀ x y, U x y * V y x = (m:K)⁻¹)
    (s : Finset X) (t : Finset Y)
    (hs : ∀ i ∈ s, ∀ j ∉ s, ∑ y ∈ t, U i y * V y j = 0)
    (ha : p * s.card = m) (hb : p * t.card = m) :
    p^2 ∣ m := by
  obtain ⟨d,hd⟩ := crossed_ranks U V hVU m hm.ne' hflat s t hs
  refine ⟨d, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hm
  calc
    m * m = (p*s.card)*(p*t.card) := by rw [ha,hb]
    _ = p^2 * (s.card*t.card) := by ring
    _ = _ := by rw [hd]; ring

#print axioms trace_nat
#print axioms crossed_ranks
#print axioms axis_obstruction


/-- Arithmetic output of the local splitting, on one row space.
 The integer d is common to every column class. -/
theorem local_multiplicities {J : Type*} (E : Matrix X X K)
    (F D : J → Matrix X X K) (p m a : ℕ) (b : J → ℕ) (hp : p ≠ 0) (hm : m ≠ 0)
    (he : E * E = E) (hf : ∀ j, F j * F j = F j)
    (hD : ∀ j, D j = F j + (p:K)⁻¹ • E)
    (htrace : ∀ j, (D j).trace = (a:K)*b j/m) :
    ∃ d : ℕ, ∀ j, ∃ r : ℕ, p * (a * b j) = m * (p * r + d) := by
  obtain ⟨d,hd⟩ := trace_nat E he
  refine ⟨d, ?_⟩
  intro j
  obtain ⟨r,hr⟩ := trace_nat _ (hf j)
  refine ⟨r, ?_⟩
  have h := htrace j
  rw [hD,Matrix.trace_add,Matrix.trace_smul (p:K)⁻¹ E,hd,hr,smul_eq_mul] at h
  have hp' : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hm' : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hz : (p:K) * (a*b j : K) = (m:K) * ((p:K)*r+d) := by
    field_simp at h
    linear_combination -h
  exact_mod_cast hz

/-- A divisibility by m even when p is a divisor of m. -/
theorem difference_divisibility {p m a b c d s t : ℕ} (hp : 0 < p)
    (h1 : p * (a * b) = m * (p * s + d))
    (h2 : p * (a * c) = m * (p * t + d)) :
    (m:ℤ) ∣ (a:ℤ) * ((b:ℤ) - c) := by
  refine ⟨(s:ℤ) - t, ?_⟩
  have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have ha : (p:ℤ) * (a * b : ℤ) = m * ((p:ℤ)*s + d) := by exact_mod_cast h1
  have hb : (p:ℤ) * (a * c : ℤ) = m * ((p:ℤ)*t + d) := by exact_mod_cast h2
  apply mul_left_cancel₀ hp'
  linear_combination ha - hb

/-- Arithmetic step in the joint multiplicity bound. The premise is the
squared-norm identity of the extremal coefficient, with an integer norm. -/
theorem valuation_bound {p m D c : ℕ} (hp : Nat.Prime p) (hm : m ≠ 0)
    (he : m^m = p^(p*D) * c) :
    p*D ≤ m*m.factorization p := by
  have hdv : p^(p*D) ∣ m^m := ⟨c,he⟩
  have hh := (Nat.factorization_le_iff_dvd
    (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hm)).mpr hdv
  have hh' := hh p
  simpa [Nat.factorization_pow, Finsupp.smul_apply,smul_eq_mul,hp.factorization_self] using hh'

#print axioms local_multiplicities
#print axioms difference_divisibility
#print axioms valuation_bound


/-- At a child with a positive multiplicity below p the product of counts
is coprime to p when m has valuation exactly one. -/
theorem child_nondivisibility {p m d r a b : ℕ}
    (hp : p.Prime) (hm : ¬ p^2 ∣ m)
    (hd : 0 < d) (hs : d < p)
    (h : p*(a*b) = m*(p*r+d)) :
    ¬ p ∣ a*b := by
  intro hdiv
  have hn : ¬p ∣ p*r+d := by
    intro ht
    have hdv := (Nat.dvd_add_right (dvd_mul_right p r)).mp ht
    exact (not_le.mpr hs) (Nat.le_of_dvd hd hdv)
  have hz : p^2 ∣ m*(p*r+d) := by
    rw [← h,pow_two]
    exact Nat.mul_dvd_mul_left p hdiv
  have hc : Nat.Coprime p (p*r+d) := hp.coprime_iff_not_dvd.mpr hn
  exact hm ((hc.pow_left 2).dvd_of_dvd_mul_right hz)

/-- Distinct active levels are impossible when m < p² and p divides m.
The crossed-rank hypothesis needs only the row count at the shallower
level and the column count at the deeper one. -/
theorem one_active_level {G : Type*} {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hsmall : m < p^2) (hpm : p ∣ m)
    (level a b d r : G → ℕ)
    (hloc : ∀ g, p * (a g * b g) = m * (p * r g + d g))
    (hrank : ∀ g, p * d g ≤ m)
    (hcross : ∀ g h, level g < level h → m ∣ a g * b h) :
    ∀ g h, 0 < d g → 0 < d h → level g = level h := by
  have hm2 : ¬ p^2 ∣ m := fun h => (not_le.mpr hsmall) (Nat.le_of_dvd hm h)
  have nondiv : ∀ g, 0 < d g → ¬ p ∣ a g * b g := by
    intro g hd
    have hs : d g < p := by
      have hv := lt_of_le_of_lt (hrank g) hsmall
      rw [pow_two] at hv
      exact Nat.lt_of_mul_lt_mul_left hv
    exact child_nondivisibility hp hm2 hd hs (hloc g)
  have no_lt : ∀ g h, 0 < d g → 0 < d h → ¬ level g < level h := by
    intro g h hg hh hlt
    rcases hp.dvd_mul.mp (dvd_trans hpm (hcross g h hlt)) with ha | hb
    · exact nondiv g hg (dvd_mul_of_dvd_left ha _)
    · exact nondiv h hh (dvd_mul_of_dvd_right hb _)
  intro g h hg hh
  exact le_antisymm (le_of_not_gt (no_lt h g hh hg)) (le_of_not_gt (no_lt g h hg hh))

#print axioms one_active_level

end Fuglede


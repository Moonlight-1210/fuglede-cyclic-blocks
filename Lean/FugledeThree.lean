import FugledeRank
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sibling counts, two-prime marginals, and simultaneous packing of a
three-coordinate array. All matrix inputs below are nonnegative integers. -/
open Finset
namespace Fuglede.Three

variable {p q r Q : ℕ} {U V : Type*} [Fintype U] [Fintype V]

/-- The depth-i p-digit counts above a fixed low p-prefix, sliced by the r digit.
The mixed p,q zero gives the congruence and a complete p-cycle. The p,r zero
would make all sibling differences independent of the r digit. -/
theorem sibling_obstruction (hp : 0 < p) (hr : 0 < r) (hpr : Nat.Coprime p q)
    (hqr : Nat.Coprime q r) (hQ : q ∣ Q) (hn : ¬ p ∣ Q) (hsmall : Q ≤ p*q)
    (M : Fin r → U → Fin p → ℕ)
    (hsize : ∀ z, ∑ u, ∑ i, M z u i = Q)
    (hfull : ∃ u, ∀ i, 0 < ∑ z, M z u i)
    (hmod : ∀ u i j, (∑ z, M z u i) ≡ (∑ z, M z u j) [MOD q])
    (hconst : ∀ z w u i j, M z u i + M w u j = M z u j + M w u i) : False := by
  classical
  let z₀ : Fin r := ⟨0,hr⟩
  let : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  have ex (u : U) : ∃ i, ∀ j, M z₀ u i ≤ M z₀ u j := by
    obtain ⟨i,_,hi⟩ := exists_min_image univ (M z₀ u) univ_nonempty
    exact ⟨i, fun j => hi j (mem_univ _)⟩
  choose b hb using ex
  let D := fun u i => M z₀ u i - M z₀ u (b u)
  have decomp (z : Fin r) (u : U) (i : Fin p) : M z u i = D u i + M z u (b u) := by
    have h := hconst z z₀ u i (b u)
    have ht := hb u i
    unfold D
    omega
  have hsum (u : U) (i : Fin p) :
      (∑ z, M z u i) = r * D u i + ∑ z, M z u (b u) := by
    calc
      _ = ∑ z, (D u i + M z u (b u)) := Fintype.sum_congr _ _ (fun z => decomp z u i)
      _ = _ := by rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have hd (u : U) (i : Fin p) : q ∣ D u i := by
    have h := hmod u i (b u)
    rw [hsum] at h
    have ht : r * D u i ≡ 0 [MOD q] := Nat.ModEq.add_right_cancel'
      (∑ z, M z u (b u)) (by rw [zero_add]; exact h)
    exact hqr.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp ht)
  obtain ⟨u, hfull⟩ := hfull
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero (hfull (b u)).ne'
  have hpos : 0 < ∑ w, M z w (b w) :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨u,mem_univ _,Nat.pos_of_ne_zero hz⟩
  have he : Q = (∑ w, ∑ i, D w i) + p * ∑ w, M z w (b w) := by
    rw [← hsize z,mul_sum,← sum_add_distrib]
    refine Fintype.sum_congr _ _ fun w => ?_
    calc
      _ = ∑ i, (D w i + M z w (b w)) := Fintype.sum_congr _ _ (decomp z w)
      _ = _ := by rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have hd' : q ∣ ∑ w, ∑ i, D w i := dvd_sum fun w _ => dvd_sum fun i _ => hd w i
  have hh : q ∣ p * ∑ w, M z w (b w) := (Nat.dvd_add_right hd').mp (he ▸ hQ)
  have hle := Nat.le_of_dvd hpos (hpr.symm.dvd_of_dvd_mul_left hh)
  have heq : Q = p*q := Nat.le_antisymm hsmall (by
    rw [he]
    exact (Nat.mul_le_mul_left p hle).trans (Nat.le_add_left ..))
  exact hn (heq ▸ dvd_mul_right p q)

#print axioms sibling_obstruction



/-- Vanishing mixed differences at two top digits. -/
def Box (C : Fin p → Fin q → ℕ) : Prop :=
  ∀ i k j l, C i j + C k l = C i l + C k j

/-- A nonnegative integral box is a sum of whole lines in both directions. -/
theorem lines (hp : 0 < p) (hq : 0 < q) (C : Fin p → Fin q → ℕ)
    (h : Box C) : ∃ (a : Fin p → ℕ) (b : Fin q → ℕ), ∀ i j, C i j = a i + b j := by
  let : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  let j₀ : Fin q := ⟨0,hq⟩
  obtain ⟨k,_,hk⟩ := exists_min_image univ (fun i => C i j₀) univ_nonempty
  refine ⟨fun i => C i j₀ - C k j₀, C k, ?_⟩
  intro i j
  have hm : C k j₀ ≤ C i j₀ := hk i (mem_univ _)
  have he := h i k j j₀
  dsimp only
  omega

theorem line_mass (hp : 0 < p) (hq : 0 < q)
    (C : U → Fin p → Fin q → ℕ) (h : ∀ u, Box (C u)) :
    ∃ x y, (∑ u, ∑ i, ∑ j, C u i j) = q*x + p*y := by
  choose a b he using fun u => lines hp hq (C u) (h u)
  refine ⟨∑ u, ∑ i, a u i, ∑ u, ∑ j, b u j, ?_⟩
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine Fintype.sum_congr _ _ fun u => ?_
  simp only [he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    mul_sum]

/-- A mixed p,q box with mass prime to q supplies a full p-cycle in a
p marginal and gives sibling counts congruent modulo q at every prefix. -/
theorem mixed_marginals (hp : 0 < p) (hq : 0 < q) (hnr : ¬q ∣ r)
    (C : U → V → Fin p → Fin q → ℕ) (hbox : ∀ u v, Box (C u v))
    (hsize : ∑ u, ∑ i, ∑ v, ∑ j, C u v i j = r) :
    (∃ u, ∀ i, 0 < ∑ v, ∑ j, C u v i j) ∧
    (∀ u i k, (∑ v, ∑ j, C u v i j) ≡ (∑ v, ∑ j, C u v k j) [MOD q]) := by
  classical
  choose a b he using fun u v => lines hp hq (C u v) (hbox u v)
  have hm (u : U) (i : Fin p) :
      (∑ v, ∑ j, C u v i j) = q * (∑ v, a u v i) + ∑ v, ∑ j, b u v j := by
    simp only [he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_id,mul_sum]
  constructor
  · have hn : ∃ u, 0 < ∑ v, ∑ j, b u v j := by
      by_contra! hz
      apply hnr
      rw [← hsize]
      refine dvd_sum fun u _ => dvd_sum fun i _ => ?_
      rw [hm u i,Nat.eq_zero_of_le_zero (hz u),add_zero]
      exact dvd_mul_right .. 
    obtain ⟨u,hu⟩ := hn
    refine ⟨u,fun i => ?_⟩
    rw [hm]
    exact hu.trans_le (Nat.le_add_left ..)
  · intro u i k
    rw [hm,hm]
    simp [Nat.ModEq,Nat.add_mod]

#print axioms line_mass
#print axioms mixed_marginals



/-- A two-prime box array rules out constant p sibling differences across
the r digit in its p marginal. The hypothesis tying C and M is a count,
not a condition on any chosen set of frequencies. -/
theorem incompatible (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : Nat.Coprime p q) (hqr : Nat.Coprime q r) (hnr : ¬q ∣ r)
    (hQ : q ∣ Q) (hn : ¬p ∣ Q) (hsmall : Q ≤ p*q)
    (C : Fin Q → U → V → Fin p → Fin q → ℕ)
    (M : Fin r → U → Fin p → ℕ)
    (hbox : ∀ t u v, Box (C t u v))
    (hcount : ∀ t, ∑ u, ∑ i, ∑ v, ∑ j, C t u v i j = r)
    (hsize : ∀ z, ∑ u, ∑ i, M z u i = Q)
    (hmarg : ∀ u i, (∑ z, M z u i) = ∑ t, ∑ v, ∑ j, C t u v i j)
    (hconst : ∀ z w u i j, M z u i + M w u j = M z u j + M w u i) : False := by
  have hx (t) := mixed_marginals hp hq hnr (C t) (hbox t) (hcount t)
  refine sibling_obstruction hp hr hpq hqr hQ hn hsmall M hsize ?_ ?_ hconst
  · let t : Fin Q := ⟨0,Nat.pos_of_ne_zero (fun e => hn (by rw [e]; exact dvd_zero p))⟩
    obtain ⟨u,hu⟩ := (hx t).1
    refine ⟨u,fun i => ?_⟩
    rw [hmarg]
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨t,mem_univ _,hu i⟩
  · intro u i j
    rw [hmarg,hmarg]
    induction (univ : Finset (Fin Q)) using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert t s ht ih =>
      rw [sum_insert ht,sum_insert ht]
      exact ((hx t).2 u i j).add ih

#print axioms incompatible





section Packing

variable {X Y Z W : Type*}

/-- For fixed leading p and q words, two points with the same r digit
are either equal or differ in both other coordinates. In the second case
the order inequalities on mixed modes force the whole class into one
r digit. The quantity d is the p-order exponent, an ultrametric. -/
theorem isolated_digit [LinearOrder W] (f : X → Y) (g : X → Z) (d : X → X → W)
    (ultra : ∀ x y z, d x y ≤ max (d x z) (d y z))
    (isos : ∀ x y z, d x y < d x z → d x z = d y z)
    (pair : ∀ x y, x ≠ y → g x = g y → f x ≠ f y)
    (exclude : ∀ x y z, x ≠ y → g x = g y → g x ≠ g z →
      d x y ≤ d x z → d x y < d x z ∧ f x = f z)
    (symm : ∀ x y, d x y = d y x)
    {x y : X} (hne : x ≠ y) (he : g x = g y) :
    ∀ z, g x = g z := by
  intro z
  by_contra hz
  have hyz : g y ≠ g z := he ▸ hz
  have hd : d x y ≤ d x z := by
    rcases le_max_iff.mp (ultra x y z) with hl | hr
    · exact hl
    · have hy := (exclude y x z hne.symm he.symm hyz ((symm y x).trans_le hr)).1
      rw [isos y x z hy] at hr
      exact hr
  obtain ⟨ht,hf⟩ := exclude x y z hne he hz hd
  rw [isos x y z ht] at hd
  have hg := (exclude y x z hne.symm he.symm hyz ((symm y x).trans_le hd)).2
  exact pair x y hne he (hf.trans hg.symm)

/-- A flat orthogonal family with a first nonconstant p-digit.
Two points agreeing there supply a nontrivial restricted orthogonality
sum across that digit partition. -/
structure RestrictedRows (X : Type*) (p r : ℕ) where
  f : X → Fin p
  U : Matrix X (Fin r) ℂ
  V : Matrix (Fin r) X ℂ
  flat : ∀ x y, U x y * V y x = (r:ℂ)⁻¹
  orth : ∀ i j, i ≠ j → ∑ y, U i y * V y j = 0
  varies : ∃ x y, f x ≠ f y
  cut : ∀ x y, x ≠ y → f x = f y →
    ∃ t : Finset (Fin r), 0 < t.card ∧ t.card < r ∧
      ∀ i j, f i ≠ f j → ∑ y ∈ t, U i y * V y j = 0

/-- A prime-length flat family has strictly fewer than r rows if a
nonconstant p-digit admits the preceding restricted sums and p < r. -/
theorem strict_capacity [Fintype X] (hr : r.Prime) (hpr : p < r)
    (D : RestrictedRows X p r) : Fintype.card X < r := by
  classical
  have hu : D.U * D.V = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst j
      simp [D.flat,hr.ne_zero]
    · simp [D.orth i j h,h]
  have hle : Fintype.card X ≤ r := by
    let L := D.V.mulVecLin
    have hi : Function.Injective L := by
      intro i j h
      have hh := congrArg (fun x => D.U.mulVec x) h
      change D.U.mulVec (D.V.mulVec i) = D.U.mulVec (D.V.mulVec j) at hh
      simpa only [Matrix.mulVec_mulVec,hu,Matrix.one_mulVec] using hh
    have hz := LinearMap.finrank_le_finrank_of_injective hi
    simpa only [Module.finrank_pi,Fintype.card_fin] using hz
  by_contra! hg
  have hc := Nat.le_antisymm hle hg
  have hinj : ¬Function.Injective D.f := by
    intro hi
    have hh := Fintype.card_le_of_injective D.f hi
    rw [hc,Fintype.card_fin] at hh
    exact hpr.not_ge hh
  unfold Function.Injective at hinj
  push Not at hinj
  obtain ⟨a,b,he,hn⟩ := hinj
  obtain ⟨t,ht,ht',hc'⟩ := D.cut a b hn he
  obtain ⟨x,y,hxy⟩ := D.varies
  let s := univ.filter fun i => D.f i = D.f x
  have hs : 0 < s.card := card_pos.mpr ⟨x,by simp [s]⟩
  have hs' : s.card < r := by
    rw [← hc, ← card_univ]
    exact card_lt_card (ssubset_iff_of_subset (filter_subset _ _ ) |>.mpr
      ⟨y,mem_univ _,by simp [hxy.symm]⟩)
  have hv := (Matrix.mul_eq_one_comm_of_card_eq X (Fin r) ℂ
    (hc.trans (Fintype.card_fin _).symm)).mp hu
  have hcomm : ∀ i ∈ s, ∀ j ∉ s, ∑ z ∈ t, D.U i z * D.V z j = 0 := by
    intro i hi j hj
    apply hc'
    simp only [s,mem_filter,mem_univ,true_and] at hi hj
    exact fun h => hj (h.symm.trans hi)
  have hd := crossed_ranks D.U D.V hv r hr.ne_zero D.flat s t hcomm
  rcases hr.dvd_mul.mp hd with h | h
  · exact hs'.not_ge (Nat.le_of_dvd hs h)
  · exact ht'.not_ge (Nat.le_of_dvd ht h)

#print axioms isolated_digit
#print axioms strict_capacity


/-- The remaining hypotheses on a cell involve only the order of a
difference, an ultrametric inequality, and a matrix on one r-slice. -/
structure Cell (X : Type*) (p r : ℕ) where
  qcoord : X → ℕ
  digit : X → Fin r
  exp : X → X → ℕ
  ultra : ∀ x y z, exp x y ≤ max (exp x z) (exp y z)
  isos : ∀ x y z, exp x y < exp x z → exp x z = exp y z
  symm : ∀ x y, exp x y = exp y x
  pair : ∀ x y, x ≠ y → digit x = digit y → qcoord x ≠ qcoord y
  exclude : ∀ x y z, x ≠ y → digit x = digit y → digit x ≠ digit z →
    exp x y ≤ exp x z → exp x y < exp x z ∧ qcoord x = qcoord z
  localRows : (∃ x y : X, x ≠ y) → (∀ x y, digit x = digit y) →
    Nonempty (RestrictedRows X p r)

theorem cell_capacity [Fintype X] (hr : r.Prime) (hpr : p < r)
    (D : Cell X p r) :
    Fintype.card X ≤ r ∧ (Fintype.card X = r → Function.Injective D.digit) := by
  by_cases h : Function.Injective D.digit
  · exact ⟨(Fintype.card_le_of_injective _ h).trans_eq (Fintype.card_fin _),fun _ => h⟩
  unfold Function.Injective at h
  push Not at h
  obtain ⟨x,y,he,hn⟩ := h
  have hg := isolated_digit D.qcoord D.digit D.exp D.ultra D.isos D.pair
    D.exclude D.symm hn he
  obtain ⟨R⟩ := D.localRows ⟨x,y,hn⟩ (fun u v => (hg u).symm.trans (hg v))
  have hsmall := strict_capacity hr hpr R
  exact ⟨hsmall.le,fun he => (hsmall.ne he).elim⟩

/-- Equality in the global packing count forces every leading word
to occur exactly once, including all r digits. -/
theorem packing [Fintype X] [Fintype Y] [DecidableEq Y]
    (hr : r.Prime) (hpr : p < r) (labels : X → Y) (z : X → Fin r)
    (hm : Fintype.card X = Fintype.card Y * r)
    (D : ∀ y, Cell {x // labels x = y} p r)
    (hD : ∀ y x, (D y).digit x = z x) :
    Function.Bijective (fun x => (labels x,z x)) := by
  classical
  have hall (y) := cell_capacity hr hpr (D y)
  have hsum : (∑ y, Fintype.card {x // labels x = y}) = ∑ _ : Y, r := by
    rw [← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv labels),
      hm,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  have heq (y : Y) : Fintype.card {x // labels x = y} = r := by
    by_contra h
    exact (sum_lt_sum (s := univ) (f := fun y => Fintype.card {x // labels x = y})
      (g := fun _ => r) (fun y _ => (hall y).1)
      ⟨y,mem_univ _,lt_of_le_of_ne (hall y).1 h⟩).ne hsum
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by rw [Fintype.card_prod,Fintype.card_fin,hm]⟩
  intro a b h
  obtain ⟨hf,hg⟩ := Prod.mk.inj h
  have hu := (hall (labels b)).2 (heq _)
  have he : (⟨a,hf⟩ : {x // labels x = labels b}) = ⟨b,rfl⟩ := by
    apply hu
    rw [hD,hD]
    exact hg
  exact congrArg Subtype.val he

#print axioms packing



variable {G : Type*} [AddCommGroup G]

/-- A packing theorem must also be checked on every translate. A single
choice of representative digits would only show an injective code. -/
theorem tiles_of_translated_labels (A : X → G) (labels : G → Y)
    (target : Y) (h : ∀ g, Function.Bijective (fun x => labels (g - A x))) :
    Function.Bijective (fun z : X × {t // labels t = target} => A z.1 + z.2.1) := by
  constructor
  · rintro ⟨x,t⟩ ⟨u,v⟩ he
    change A x + t.val = A u + v.val at he
    have hx : (A x + t.val) - A x = t.val := by abel
    have hu : (A x + t.val) - A u = v.val := by rw [he]; abel
    have hxu : x = u := by
      apply (h (A x + t.val)).1
      dsimp only
      rw [hx,hu,t.property,v.property]
    subst u
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
  · intro g
    obtain ⟨x,hx⟩ := (h g).2 target
    refine ⟨(x,⟨g - A x,hx⟩),?_⟩
    dsimp only
    abel

/-- The same labels and target work simultaneously for every row list
for which the cell data can be constructed after arbitrary translation. -/
theorem common_box [Fintype X] [Fintype Y] [DecidableEq Y]
    (hr : r.Prime) (hpr : p < r) (A : X → G) (labels : G → Y) (z : G → Fin r)
    (target : Y × Fin r)
    (hm : Fintype.card X = Fintype.card Y * r)
    (D : ∀ (g : G) (y : Y), Cell {x // labels (g - A x) = y} p r)
    (hD : ∀ g y x, (D g y).digit x = z (g - A x)) :
    Function.Bijective (fun t : X × {u // (labels u,z u) = target} => A t.1 + t.2.1) := by
  apply tiles_of_translated_labels A (fun u => (labels u,z u)) target
  intro g
  exact packing hr hpr (fun x => labels (g - A x)) (fun x => z (g - A x)) hm (D g) (hD g)

#print axioms common_box

end Packing
end Fuglede.Three

import FugledeDigitsMasks
import FugledeBlocksFactor

/-!
Assemble rectangular local frames into a single multilevel determinant.
The embedding frames only need be orthogonal within each level. Between
levels no alignment of bases, or commutation, is needed.
-/

noncomputable section
namespace Fuglede.Digits
open Matrix Finset Fuglede.Blocks

variable {X G J : Type*} [Fintype X] [DecidableEq X] [Fintype G] [Fintype J] [DecidableEq J]

omit [Fintype G] in
theorem det_add_disjoint (s : Finset G) (D : G → Matrix X X ℂ)
    (ho : ∀ g ∈ s, ∀ h ∈ s, g ≠ h → D g * D h = 0) :
    (1 + ∑ g ∈ s, D g).det = ∏ g ∈ s, (1 + D g).det := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert g s hg ih =>
    have hz : D g * (∑ h ∈ s, D h) = 0 := by
      rw [mul_sum]
      exact sum_eq_zero (fun h hh => ho _ (mem_insert_self _ _) _ (mem_insert_of_mem hh)
        (fun he => hg (he.symm ▸ hh)))
    rw [sum_insert hg, prod_insert hg, ← ih (fun u hu v hv =>
      ho _ (mem_insert_of_mem hu) _ (mem_insert_of_mem hv)), ← det_mul]
    congr 1
    rw [add_mul, one_mul, mul_add, mul_one, hz, add_zero]
    abel

/-- A local map is encoded in independent finite frames. T is a fixed
change of input coordinates, e.g. the inverse of the original transition. -/
structure Tower (X J G : Type*) [Fintype X] [DecidableEq X] [Fintype J] where
  depth : ℕ
  level : G → ℕ
  hlevel : ∀ g, level g < depth
  n : G → ℕ
  L : ∀ g, Matrix X (Fin (n g)) ℂ
  R : ∀ g, Matrix (Fin (n g)) X ℂ
  retract : ∀ g, R g * L g = 1
  orth : ∀ g h, level g = level h → g ≠ h → R g * L h = 0
  P : ∀ g, J → Matrix (Fin (n g)) (Fin (n g)) ℂ
  S : ∀ g, J → Matrix (Fin (n g)) (Fin (n g)) ℂ
  H : G → J → J → ℂ
  W : ∀ g, Matrix (Fin (n g)) (Fin (n g)) ℂ
  T : ∀ g, Matrix (Fin (n g)) (Fin (n g)) ℂ
  hr : ∀ g, Resolution (P g)
  hc : ∀ g, Resolution (S g)
  hh : ∀ g, Hadamard (H g)
  hu : ∀ g, Permuted (P g) (S g) (W g) (H g)

namespace Tower
variable (M : Tower X J G)

def transition (Z : G → Matrix J J ℂ) (g : G) : Matrix (Fin (M.n g)) (Fin (M.n g)) ℂ :=
  mask (M.P g) (M.S g) (M.W g) (Z g) * M.T g

def delta (Z : G → Matrix J J ℂ) (g : G) : Matrix X X ℂ :=
  M.L g * (M.transition Z g - 1) * M.R g

def layer (Z : G → Matrix J J ℂ) (k : ℕ) : Matrix X X ℂ :=
  1 + ∑ g ∈ univ.filter (fun g => M.level g = k), M.delta Z g

omit [DecidableEq J] in
theorem layer_det (Z : G → Matrix J J ℂ) (k : ℕ) :
    (M.layer Z k).det = ∏ g ∈ univ.filter (fun g => M.level g = k), (M.transition Z g).det := by
  unfold layer
  rw [det_add_disjoint]
  · apply prod_congr rfl
    intro g _
    rw [delta, det_one_add_mul_comm, ← Matrix.mul_assoc, M.retract, Matrix.one_mul]
    simp
  · intro g hg h hh hne
    have he := (mem_filter.mp hg).2.trans (mem_filter.mp hh).2.symm
    unfold delta
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (M.R g), M.orth g h he hne]
    simp

omit [DecidableEq J] in
theorem chain_det (Z : G → Matrix J J ℂ) :
    (Path.chain (M.layer Z) M.depth).det = ∏ g, (M.transition Z g).det := by
  rw [Path.chain_det]
  simp_rw [M.layer_det]
  exact prod_fiberwise_of_maps_to (fun g _ => mem_range.mpr (M.hlevel g)) _

/-- The sole global matrix hypothesis is assembly of the transitions.
All local exponents and determinant factors are produced by the theorem. -/
theorem factorization (B : Paths X J G) (U : Matrix X X ℂ) (hn : 2 < Fintype.card J)
    (hchain : ∀ Z, B.mask Z = Path.chain (M.layer Z) M.depth * U) :
    ∃ c d r, Shape B c d r ∧
      (∀ g, M.n g = Fintype.card J * d g + ∑ i, ∑ j, r g i j) ∧
      ∀ g i j, (M.P g i * gram (M.S g) (M.W g) j * M.P g i).trace =
        (r g i j:ℂ) + (d g:ℂ) / (Fintype.card J:ℂ) := by
  have h (g : G) := hadamard_determinant (M.hr g) (M.hc g) (M.hh g) (M.hu g) hn
  choose d r c hc using h
  refine ⟨(∏ g, c g * (M.T g).det) * U.det,d,r,?_,?_, fun g => (hc g).2.2.1⟩
  · intro Z
    have hdet (g : G) : (M.transition Z g).det =
        c g * (M.T g).det * (Z g).det ^ d g * (∏ i, ∏ j, Z g i j ^ r g i j) := by
      rw [transition, det_mul, (hc g).2.2.2]
      ring
    rw [hchain, det_mul, M.chain_det]
    simp only [hdet, prod_mul_distrib, residual]
    ring
  · intro g
    simpa only [Fintype.card_fin] using (hc g).2.1

private theorem chain_congr {L T : ℕ → Matrix X X ℂ} (a : ℕ)
    (he : ∀ k < a, L k = T k) : Path.chain L a = Path.chain T a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Path.chain, Path.chain, he a (by omega), ih (fun k hk => he k (by omega))]

omit [DecidableEq J] in
/-- The ordered matrix assembly follows from the nested partitions.
At a single level the two required compatibilities are equality of the
transition operators and identification of their scalar edge weights. -/
theorem assembly {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (B : Paths X J G) (H : G → Matrix J J ℂ) (hH : ∀ g, Flat (H g))
    (P : ℕ → R → Matrix X X ℂ) (Q : ℕ → C → Matrix X X ℂ)
    (x : X → ℕ → R) (y : X → ℕ → C) (F : X → Matrix X X ℂ)
    (hp : ∀ r k, k < M.depth → ∀ i, P (k+1) (x r (k+1)) * P (k+1) i =
      if x r (k+1) = i then P (k+1) (x r (k+1)) else 0)
    (hq : ∀ s k, k < M.depth → ∀ j, Q k j * F s = if y s k = j then F s else 0)
    (hd : ∀ r k, k < M.depth → P (k+1) (x r (k+1)) * P k (x r k) = P (k+1) (x r (k+1)))
    (hcom : ∀ r k, k < M.depth → ∀ j, Q k j * P k (x r k) = P k (x r k) * Q k j)
    (hout : ∀ r, P M.depth (x r M.depth) =
      diagonal (fun t => if x r M.depth = x t M.depth then 1 else 0))
    (hin : ∀ s, F s * B.mask H = B.mask H * diagonal (fun t => if y s 0 = y t 0 then 1 else 0))
    (z : (G → Matrix J J ℂ) → ℕ → R → C → ℂ)
    (hstep : ∀ Z k, k < M.depth → M.layer Z k = Path.step (P (k+1)) (Q k) (z Z k))
    (hedge : ∀ Z r s k, k < M.depth → z Z k (x r (k+1)) (y s k) =
      ∏ g ∈ (B.visit r s).filter (fun g => M.level g = k),
        Z g (B.edge r s g).1 (B.edge r s g).2 / H g (B.edge r s g).1 (B.edge r s g).2) :
    ∀ Z, B.mask Z = Path.chain (M.layer Z) M.depth * B.mask H := by
  intro Z
  rw [chain_congr (T := fun k => Path.step (P (k+1)) (Q k) (z Z k)) M.depth (hstep Z),
    ← Path.mask_formula (B.mask H) P Q (z Z) x y F M.depth hp hq hd hcom hout hin]
  ext r s
  let w (V : G → Matrix J J ℂ) (g : G) := V g (B.edge r s g).1 (B.edge r s g).2
  have hw : (∏ k ∈ range M.depth, z Z k (x r (k+1)) (y s k)) =
      (∏ g ∈ B.visit r s, w Z g) / (∏ g ∈ B.visit r s, w H g) := by
    rw [← prod_div_distrib, ← prod_fiberwise_of_maps_to (t := range M.depth)
      (fun g _ => mem_range.mpr (M.hlevel g))]
    exact prod_congr rfl (fun k hk => hedge Z r s k (mem_range.mp hk))
  have hn : (∏ g ∈ B.visit r s, w H g) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro g _ hzero
    have h := hH g (B.edge r s g).1 (B.edge r s g).2
    change w H g * _ = 1 at h
    rw [hzero,zero_mul] at h
    exact zero_ne_one h
  simp only [Matrix.of_apply,hw]
  change B.A r s * (∏ g ∈ B.visit r s, w Z g) =
    ((∏ g ∈ B.visit r s, w Z g) / (∏ g ∈ B.visit r s, w H g)) *
      (B.A r s * (∏ g ∈ B.visit r s, w H g))
  rw [mul_left_comm, div_mul_cancel₀ _ hn]

#print axioms assembly
#print axioms chain_det
#print axioms factorization
end Tower
end Fuglede.Digits


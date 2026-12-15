import FugledeDigitsAssembly
import FugledeBlocksCorner

/-! Direct assembly inside a single ambient space, without a choice of
local bases. The pointwise determinant identity comes from the child
projections, their common parent, and the dephased Gram comparison. -/

noncomputable section
namespace Fuglede.Digits
open Matrix Finset Fuglede.Blocks

variable {X G J : Type*} [Fintype X] [DecidableEq X] [Fintype G] [Fintype J] [DecidableEq J]

def ambientLayer (level : G → ℕ) (D : G → Matrix X X ℂ)
    (M : G → Matrix J J ℂ → Matrix X X ℂ) (Z : G → Matrix J J ℂ) (k : ℕ) :=
  (1 : Matrix X X ℂ) + ∑ g ∈ univ.filter (fun g => level g = k), (M g (Z g) - D g)

theorem ambient_chain (depth : ℕ) (level : G → ℕ) (hl : ∀ g, level g < depth)
    (D : G → Matrix X X ℂ) (M : G → Matrix J J ℂ → Matrix X X ℂ)
    (hi : ∀ g, D g * D g = D g)
    (ho : ∀ g h, level g = level h → g ≠ h → D g * D h = 0)
    (hs : ∀ g Z, D g * M g Z = M g Z ∧ M g Z * D g = M g Z)
    (c : G → ℂ) (d : G → ℕ) (r : G → J → J → ℕ)
    (hdet : ∀ g (Z : Matrix J J ℂ), (1 - D g + M g Z).det =
      c g * Z.det ^ d g * ∏ i, ∏ j, Z i j ^ r g i j)
    (Z : G → Matrix J J ℂ) :
    (Path.chain (ambientLayer level D M Z) depth).det =
      (∏ g, c g) * (∏ g, (Z g).det ^ d g) * residual r Z := by
  let V (g : G) := M g (Z g) - D g
  have hright (g : G) : V g * D g = V g := by
    rw [show V g = _ from rfl, Matrix.sub_mul, (hs g _).2, hi]
  have hleft (g : G) : D g * V g = V g := by
    rw [show V g = _ from rfl, Matrix.mul_sub, (hs g _).1, hi]
  have hlayer (k : ℕ) :
      (ambientLayer level D M Z k).det =
        ∏ g ∈ univ.filter (fun g => level g = k), (1 - D g + M g (Z g)).det := by
    unfold ambientLayer
    rw [det_add_disjoint]
    · apply prod_congr rfl
      intro g _
      congr 1
      abel
    · intro g hg h hh hne
      have he := (mem_filter.mp hg).2.trans (mem_filter.mp hh).2.symm
      change V g * V h = 0
      rw [← hright g, ← hleft h, ← Matrix.mul_assoc, Matrix.mul_assoc (V g),
        ho g h he hne, Matrix.mul_zero, Matrix.zero_mul]
  rw [Path.chain_det]
  simp_rw [hlayer]
  rw [prod_fiberwise_of_maps_to (fun g _ => mem_range.mpr (hl g))]
  simp only [hdet, prod_mul_distrib, residual]

theorem ambient_shape (B : Paths X J G) (U : Matrix X X ℂ)
    (depth : ℕ) (level : G → ℕ) (hl : ∀ g, level g < depth)
    (D : G → Matrix X X ℂ) (P S : G → J → Matrix X X ℂ) (H : G → J → J → ℂ)
    (hn : 2 < Fintype.card J)
    (ho : ∀ g h, level g = level h → g ≠ h → D g * D h = 0)
    (hP : ∀ g, Children (D g) (P g)) (hS : ∀ g, Children (D g) (S g))
    (hH : ∀ g, Hadamard (H g)) (hc : ∀ g, Common (P g) (S g) (H g))
    (ha : ∀ Z, B.mask Z =
      Path.chain (ambientLayer level D (fun g Z => transition (P g) (S g) (H g) Z) Z) depth * U) :
    ∃ c d r, Shape B c d r ∧
      (∀ g, dim (D g) = Fintype.card J * d g + ∑ i, ∑ j, r g i j) ∧
      ∀ g i j, (P g i * S g j).trace = (r g i j:ℂ) + (d g:ℂ) / (Fintype.card J:ℂ) := by
  have he (g : G) := parent_determinant (hP g) (hS g) (hH g) (hc g) hn
  choose d r c h using he
  let M (g : G) (Z : Matrix J J ℂ) := transition (P g) (S g) (H g) Z
  have hc' := ambient_chain depth level hl D M (fun g => (hP g).parent.1) ho
    (fun g Z => support (hP g) (hS g) (H g) Z) c d r (fun g => (h g).2.2.2)
  refine ⟨(∏ g, c g) * U.det, d, r, ?_, fun g => (h g).2.1, fun g => (h g).2.2.1⟩
  intro Z
  rw [ha, det_mul, hc' Z]
  ring

#print axioms ambient_chain
#print axioms ambient_shape
end Fuglede.Digits


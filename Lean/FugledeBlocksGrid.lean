import FugledeBlocksAxes
import FugledeDigitsSelection

/-! The concrete grid of cyclic parents, with unused labels set to zero. -/
namespace Fuglede.Blocks
open Matrix Fuglede.Digits
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {p a : ℕ}

def valid (g : Parent p a) : Prop :=
  g.2.1.val < p^g.1.val ∧ g.2.2.val < p^opp a g.1.val

instance (g : Parent p a) : Decidable (valid g) := by unfold valid; infer_instance

def gridD (U V : Matrix X X ℂ) (x y : X → ℕ) (g : Parent p a) : Matrix X X ℂ :=
  if valid g then
    axis x (p^g.1.val) g.2.1.val *
      (U * axis y (p^opp a g.1.val) g.2.2.val * V)
  else 0

def gridH (g : Parent p a) := selected p a (fun _ _ => 0) (List.range a) g

def gridM (U V : Matrix X X ℂ) (x y : X → ℕ) (g : Parent p a)
    (Z : Matrix (Fin p) (Fin p) ℂ) : Matrix X X ℂ :=
  if valid g then
    transition (rowKids p g.1.val g.2.1.val x)
      (fun j => U * rowKids p (opp a g.1.val) g.2.2.val y j * V)
      (gridH g) Z
  else 0

end
end Fuglede.Blocks


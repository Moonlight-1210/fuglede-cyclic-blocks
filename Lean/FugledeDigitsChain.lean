import FugledeDigitsAmbient
import FugledeDigitsTheorem
import FugledeBlocksAxes

/-! A path identity with only two one-step checks, in actual row coordinates. -/
noncomputable section
open Matrix Finset Fuglede.Blocks Fuglede.Cyclic
namespace Fuglede.Digits

variable {X : Type*} [Fintype X] [DecidableEq X] {p a : ℕ}

def outCut (p : ℕ) (A : X → ℕ) (i : X) (k : ℕ) := axis A (p^k) (A i)

def oneColumn (U : Matrix X X ℂ) (j : X) :=
  U * diagonal (fun t => if j = t then (1:ℂ) else 0)

theorem oneColumn_endpoint (p : ℕ) (A : X → ℕ) (U T : Matrix X X ℂ) (i j : X) (k : ℕ) :
    (outCut p A i k * T * oneColumn U j) i j = (T * U) i j := by
  rw [oneColumn, ← Matrix.mul_assoc, Matrix.mul_diagonal, if_pos rfl, mul_one,
    Matrix.mul_assoc, outCut, axis, Matrix.diagonal_mul, if_pos rfl, one_mul]

theorem column_rec (p : ℕ) (A : X → ℕ) (U : Matrix X X ℂ)
    (L : ℕ → Matrix X X ℂ) (α : ℕ → ℂ) (i j : X) (a : ℕ)
    (hstep : ∀ k < a, outCut p A i (k+1) * L k * outCut p A i k =
      outCut p A i (k+1) * L k)
    (hentry : ∀ k < a, outCut p A i (k+1) * L k * oneColumn U j =
      α k • (outCut p A i (k+1) * oneColumn U j)) :
    outCut p A i a * Path.chain L a * oneColumn U j =
      (∏ k ∈ range a, α k) • (outCut p A i a * oneColumn U j) := by
  induction a with
  | zero => simp [Path.chain]
  | succ a ih =>
    specialize ih (fun k hk => hstep k (by omega)) (fun k hk => hentry k (by omega))
    rw [Path.chain, ← Matrix.mul_assoc, ← hstep a (by omega),
      Matrix.mul_assoc _ (outCut p A i a), Matrix.mul_assoc, ih, Matrix.mul_smul,
      ← Matrix.mul_assoc, hstep a (by omega), hentry a (by omega), smul_smul, prod_range_succ]

def edgeVal (hp : 0 < p) (a x y : ℕ) (Z : Parent p a → Matrix (Fin p) (Fin p) ℂ)
    (k : Fin a) : ℂ :=
  Z (parent hp a x y k) (child hp a x y k.val).1 (child hp a x y k.val).2

omit [Fintype X] [DecidableEq X] in
theorem path_value (hp : 0 < p) (A Y : X → ℕ) (T : Matrix X X ℂ)
    (Z : Parent p a → Matrix (Fin p) (Fin p) ℂ) (i j : X) :
    (paths hp a T A Y).mask Z i j = T i j * ∏ k : Fin a, edgeVal hp a (A i) (Y j) Z k := by
  simp only [Paths.mask,paths,Matrix.of_apply]
  rw [prod_image (by intro k _ l _ h; exact congrArg Prod.fst h)]
  rfl

theorem chain_to_mask (hp : 0 < p) (A Y : X → ℕ) (T U : Matrix X X ℂ)
    (L : ℕ → Matrix X X ℂ) (H Z : Parent p a → Matrix (Fin p) (Fin p) ℂ)
    (hH : ∀ g, Flat (H g)) (hU : (paths hp a T A Y).mask H = U)
    (hstep : ∀ i k, k < a → outCut p A i (k+1) * L k * outCut p A i k =
      outCut p A i (k+1) * L k)
    (hentry : ∀ i j (k : Fin a), outCut p A i (k.val+1) * L k.val * oneColumn U j =
      (edgeVal hp a (A i) (Y j) Z k * star (edgeVal hp a (A i) (Y j) H k)) •
        (outCut p A i (k.val+1) * oneColumn U j)) :
    (paths hp a T A Y).mask Z = Path.chain L a * U := by
  ext i j
  let α (k : ℕ) := if h : k < a then
    edgeVal hp a (A i) (Y j) Z ⟨k,h⟩ * star (edgeVal hp a (A i) (Y j) H ⟨k,h⟩) else 1
  have ht := column_rec p A U L α i j a (hstep i) (by
    intro k hk
    simp only [α,dif_pos hk]
    exact hentry i j ⟨k,hk⟩)
  have he := congrArg (fun M : Matrix X X ℂ => M i j) ht
  simp only [oneColumn_endpoint,Matrix.smul_apply,smul_eq_mul] at he
  have h1 : (outCut p A i a * oneColumn U j) i j = U i j := by
    simpa using oneColumn_endpoint p A U 1 i j a
  rw [h1,← Fin.prod_univ_eq_prod_range α a] at he
  rw [he,← hU,path_value,path_value,mul_left_comm,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro k _
  have hw : edgeVal hp a (A i) (Y j) H k * star (edgeVal hp a (A i) (Y j) H k) = 1 :=
    hH _ _ _
  simp only [α, dif_pos k.isLt, mul_assoc, mul_comm (star _),hw,mul_one]

#print axioms column_rec
#print axioms chain_to_mask
end Fuglede.Digits


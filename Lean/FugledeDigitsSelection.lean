import FugledeDigitsRecovery
import FugledeDigitsOrder

/-!
The parent path and both child digits are computed from the original
representatives. The all-ones choice is made at every omitted position.
-/
noncomputable section
namespace Fuglede.Digits
open Matrix Finset
open scoped ComplexConjugate

variable {I : Type*} {p a : ℕ}

/-- Unused parents are allowed. A single finite type suffices at all levels. -/
abbrev Parent (p a : ℕ) := Fin a × Fin (p^a) × Fin (p^a)

def opp (a k : ℕ) := a - 1 - k

def parent (hp : 0 < p) (a x y : ℕ) (k : Fin a) : Parent p a :=
  (k, ⟨x % p^k.val, lt_of_lt_of_le (Nat.mod_lt _ (pow_pos hp _))
    (Nat.pow_le_pow_right hp k.isLt.le)⟩,
    ⟨y % p^opp a k.val, lt_of_lt_of_le (Nat.mod_lt _ (pow_pos hp _))
    (Nat.pow_le_pow_right hp (by unfold opp; omega))⟩)

def child (hp : 0 < p) (a x y k : ℕ) : Fin p × Fin p :=
  (⟨digit p k x,Nat.mod_lt _ hp⟩, ⟨digit p (opp a k) y,Nat.mod_lt _ hp⟩)

def paths (hp : 0 < p) (a : ℕ) (A : Matrix I I ℂ) (x y : I → ℕ) :
    Paths I (Fin p) (Parent p a) where
  A := A
  visit i j := univ.image (parent hp a (x i) (y j))
  edge i j g := child hp a (x i) (y j) g.1.val

def selected (p a : ℕ) (f : ℕ → ℕ → ℕ) : List ℕ → Parent p a → Matrix (Fin p) (Fin p) ℂ
  | [], _ => Matrix.of fun _ _ => 1
  | k :: ks, g =>
    if g.1.val = k then
      localMask p ks.length (rpack p (fun l => digit p (opp a l) g.2.2.val) ks)
        (f k g.2.1.val)
    else selected p a f ks g

theorem selected_drop (f : ℕ → ℕ → ℕ) (ks : List ℕ) (g : Parent p a)
    (h : g.1.val ∉ ks) :
    selected p a f ks g = Matrix.of (fun _ _ => 1) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.mem_cons, not_or] at h
    rw [selected, if_neg h.1, ih h.2]

theorem selected_flat (hp : 0 < p) (f : ℕ → ℕ → ℕ) (ks : List ℕ) (g : Parent p a) :
    Flat (selected p a f ks g) := by
  induction ks with
  | nil => intro i j; simp [selected]
  | cons k ks ih =>
    rw [selected]
    split
    · exact local_flat hp _ _ _
    · exact ih

theorem selected_keep (hp : 0 < p) (f : ℕ → ℕ → ℕ) (ks : List ℕ) (g : Parent p a)
    (h : g.1.val ∈ ks) :
    selected p a f ks g * (selected p a f ks g)ᴴ =
      (Fintype.card (Fin p):ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ) := by
  induction ks with
  | nil => simp at h
  | cons k ks ih =>
    rw [selected]
    split
    · exact local_unitary hp _ _ _
    next hn => exact ih ((List.mem_cons.mp h).resolve_left hn)

theorem selected_singular (hp : 1 < p) (f : ℕ → ℕ → ℕ) (ks : List ℕ) (g : Parent p a)
    (h : g.1.val ∉ ks) :
    (selected p a f ks g).det = 0 := by
  rw [selected_drop f ks g h]
  exact Matrix.det_zero_of_row_eq (i := (⟨0, by omega⟩ : Fin p)) (j := ⟨1,hp⟩)
    (by intro h'; have := congrArg Fin.val h'; simp at this) rfl

theorem digit_restrict (p x k b : ℕ) (hk : k < b) :
    digit p k (x % p^b) = digit p k x := by
  unfold digit
  have hd : p^k * p ∣ p^b := by rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow _ hk
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self]

def pickedEntry (hp : 0 < p) (a x y : ℕ) (f : ℕ → ℕ → ℕ) (ks : List ℕ) (k : Fin a) : ℂ :=
  selected p a f ks (parent hp a x y k) (child hp a x y k.val).1 (child hp a x y k.val).2

def updated (p x : ℕ) (f : ℕ → ℕ → ℕ) (k : ℕ) := (digit p k x + f k (x % p^k)) % p

def other (p a y k : ℕ) := digit p (opp a k) y

theorem picked_product (hp : 0 < p) (a x y : ℕ) (f : ℕ → ℕ → ℕ) (ks : List ℕ)
    (hsub : ∀ k ∈ ks, k < a) (hord : ks.Pairwise (· < ·)) :
    ∏ k : Fin a, pickedEntry hp a x y f ks k =
      root p ks.length ^ (pack p (updated p x f) ks * rpack p (other p a y) ks) := by
  induction ks with
  | nil => simp [pickedEntry, selected, pack]
  | cons k ks ih =>
    have hk := hsub k (by simp)
    have hsub' (l : ℕ) (hl : l ∈ ks) := hsub l (by simp [hl])
    obtain ⟨hlt,hord'⟩ := List.pairwise_cons.mp hord
    let u : Fin a := ⟨k,hk⟩
    have htail : pickedEntry hp a x y f ks u = 1 := by
      unfold pickedEntry
      rw [selected_drop]
      · rfl
      · exact fun h => (lt_irrefl k) (hlt k h)
    have hprefix :
        rpack p (fun l => digit p (opp a l) (y % p^opp a k)) ks = rpack p (other p a y) ks := by
      apply rpack_congr
      intro l hl
      apply digit_restrict
      have h1 := hlt l hl
      have h2 := hsub' l hl
      unfold opp
      omega
    have hhead : pickedEntry hp a x y f (k :: ks) u =
        root p (ks.length+1) ^ (updated p x f k * rpack p (other p a y) (k::ks)) := by
      simp only [pickedEntry,selected,parent,u,↓reduceIte, hprefix, child,
        localMask, Matrix.of_apply, updated, rpack, other]
    have hother (l : Fin a) (hl : l ≠ u) :
        pickedEntry hp a x y f (k :: ks) l = pickedEntry hp a x y f ks l := by
      have hne : l.val ≠ k := fun he => hl (Fin.ext he)
      unfold pickedEntry
      rw [selected]
      split
      next he => exact (hne he).elim
      · rfl
    rw [peel hp, ← ih hsub' hord', ← hhead,
      ← mul_prod_erase univ _ (mem_univ u),
      ← mul_prod_erase univ (pickedEntry hp a x y f ks) (mem_univ u), htail, one_mul]
    congr 1
    exact prod_congr rfl (fun l hl => hother l (mem_erase.mp hl).1)

/-- Exact entrywise equality with the shorter cyclic character, jointly
for all deleted positions and all prefix translations. -/
theorem recovered (hp : 0 < p) (a : ℕ) (A : Matrix I I ℂ) (x y : I → ℕ)
    (f : ℕ → ℕ → ℕ) (ks : List ℕ) (hsub : ∀ k ∈ ks, k < a) (hord : ks.Pairwise (· < ·)) :
    (paths hp a A x y).mask (selected p a f ks) =
      Matrix.of (fun i j => A i j * root p ks.length ^
        (pack p (updated p (x i) f) ks * rpack p (other p a (y j)) ks)) := by
  ext i j
  simp only [Paths.mask,paths,Matrix.of_apply]
  rw [prod_image (by
    intro k _ l _ h
    exact congrArg Prod.fst h)]
  exact congrArg (A i j * ·) (picked_product hp a (x i) (y j) f ks hsub hord)

#print axioms picked_product
#print axioms recovered
theorem pack_all (p x k n : ℕ) :
    pack p (updated p x (fun _ _ => 0)) (List.range' k n) = x / p^k % p^n := by
  induction n generalizing k with
  | zero => simp [pack, Nat.mod_one]
  | succ n ih =>
    rw [List.range'_succ, pack, ih, pow_succ p k, ← Nat.div_div_eq_div_mul, pow_succ' p n,
      Nat.mod_mul]
    simp [updated,digit]

theorem rpack_all (p y a k n : ℕ) (hk : a = k + n) :
    rpack p (other p a y) (List.range' k n) = y % p^n := by
  induction n generalizing k with
  | zero => simp [rpack, Nat.mod_one]
  | succ n ih =>
    rw [List.range'_succ, rpack, List.length_range', ih (k+1) (by omega), pow_succ p n,
      Nat.mod_mul, add_comm]
    unfold other digit opp
    rw [show a - 1 - k = n by omega]

def kernel (p a : ℕ) (A : Matrix I I ℂ) (x y : I → ℕ) : Matrix I I ℂ :=
  Matrix.of (fun i j => A i j * root p a ^ (x i * y j))

theorem full_character (hp : 0 < p) (a : ℕ) (A : Matrix I I ℂ) (x y : I → ℕ) :
    (paths hp a A x y).mask (selected p a (fun _ _ => 0) (List.range a)) =
      kernel p a A x y := by
  rw [recovered hp a A x y _ _ (fun _ h => List.mem_range.mp h) List.pairwise_lt_range]
  ext i j
  simp only [kernel, Matrix.of_apply, List.range_eq_range',
    List.length_range', pack_all, pow_zero, Nat.div_one, rpack_all p _ a 0 a (by omega)]
  congr 1
  have h := (root_primitive hp a).pow_eq_one
  rw [pow_eq_pow_mod _ h, ← Nat.mul_mod, ← pow_eq_pow_mod _ h]

#print axioms full_character
end Fuglede.Digits


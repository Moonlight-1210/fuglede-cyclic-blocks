import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
Lifting through maps which need not preserve addition.  The relevant
hypothesis is simultaneous tiling by the compressed translates.
-/

namespace Fuglede.Digits
variable {I G K : Type*} [AddCommGroup G] [AddCommGroup K]

/-- Unique representation, with labels retained. -/
def Tiles (A : I → G) (C : Set G) : Prop := ∀ t : G, ∃! i, t - A i ∈ C

theorem tiles_iff_bijective (A : I → G) (C : Set G) :
    Tiles A C ↔ Function.Bijective (fun s : I × C => A s.1 + s.2.val) := by
  constructor
  · intro h
    constructor
    · rintro ⟨i,⟨x,hx⟩⟩ ⟨j,⟨y,hy⟩⟩ he
      change A i + x = A j + y at he
      have hij : i = j := (h (A i + x)).unique (by simpa using hx) (by rw [he]; simpa using hy)
      subst j
      have hxy := add_left_cancel he
      subst y
      rfl
    · intro t
      obtain ⟨i,hi,_⟩ := h t
      exact ⟨⟨i, ⟨t - A i,hi⟩⟩, by simp⟩
  · rintro ⟨hinj,hsur⟩ t
    obtain ⟨⟨i,⟨x,hx⟩⟩,he⟩ := hsur t
    change A i + x = t at he
    refine ⟨i, by rw [← he]; simpa using hx, ?_⟩
    intro j hj
    exact congrArg Prod.fst (hinj (a₁ := ⟨j,⟨t - A j,hj⟩⟩) (a₂ := ⟨i,⟨x,hx⟩⟩)
      (by simp [he]))

/-- Both signs matter for an arbitrary digit projection. -/
def liftComplement (P : G → K) (C : Set K) : Set G := {z | -P (-z) ∈ C}

theorem lift_iff (A : I → G) (P : G → K) (C : Set K) :
    Tiles A (liftComplement P C) ↔ ∀ t : G, ∃! i, -P (A i - t) ∈ C := by
  simp only [Tiles, liftComplement, Set.mem_ofPred_eq, neg_sub]

theorem lift_common (A : I → G) (P : G → K) (C : Set K)
    (hc : ∀ t : G, Tiles (fun i => P (A i - t)) C) :
    Tiles A (liftComplement P C) := by
  apply (lift_iff A P C).mpr
  intro t
  simpa only [zero_sub] using hc t 0

/-- Common complements of all sets with a fixed compressed spectrum
are sufficient when compression applies to every translate. -/
theorem lift_spectral (A : I → G) (P : G → K) (C : Set K)
    (Spec : (I → K) → Prop)
    (hSpec : ∀ t : G, Spec (fun i => P (A i - t)))
    (hC : ∀ V, Spec V → Tiles V C) :
    Tiles A (liftComplement P C) :=
  lift_common A P C (fun t => hC _ (hSpec t))

section Digits

variable {p a : ℕ}

def digit (p k x : ℕ) : ℕ := x / p^k % p

/-- A cyclic translation changes each digit by an additive shift which is
constant over the whole prefix. The exponent k starts at zero. -/
theorem digit_add [NeZero (p^a)] (hp : 0 < p) (k : ℕ) (hk : k < a)
    (x t : ZMod (p^a)) :
    digit p k (x+t).val = (digit p k x.val + (x.val % p^k + t.val) / p^k) % p := by
  have hd : p^k * p ∣ p^a := by rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow _ hk
  unfold digit
  rw [ZMod.val_add, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd,
    Nat.mod_mul_right_div_self, Nat.mod_add_mod]
  have he : (x.val + t.val) / p^k = x.val / p^k + (x.val % p^k + t.val) / p^k := by
    conv_lhs => rw [← Nat.mod_add_div x.val (p^k), Nat.add_comm (x.val % p^k), Nat.add_assoc,
      Nat.mul_add_div (Nat.pow_pos hp)]
  rw [he]

/-- Pack a list of retained positions, least significant first. -/
def pack (p : ℕ) (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => f k + p * pack p f ks

def compress (p a : ℕ) (ks : List ℕ) (z : ZMod (p^a) × G) :
    ZMod (p^ks.length) × G :=
  (↑(pack p (fun k => digit p k z.1.val) ks), z.2)

def shifted (p a : ℕ) (ks : List ℕ) (f : ℕ → ℕ → ℕ) (z : ZMod (p^a) × G) :
    ZMod (p^ks.length) × G :=
  (↑(pack p (fun k => (digit p k z.1.val + f k (z.1.val % p^k)) % p) ks), z.2)

theorem pack_congr (p : ℕ) (ks : List ℕ) (f g : ℕ → ℕ)
    (h : ∀ k ∈ ks, f k = g k) : pack p f ks = pack p g ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [pack, pack, h k (by simp), ih (fun j hj => h j (by simp [hj]))]

/-- Any set of positions may be kept. The proof does not assume the
compression is injective or a homomorphism. -/
theorem lift_digits [NeZero (p^a)] (hp : 0 < p) (ks : List ℕ) (hk : ∀ k ∈ ks, k < a)
    (A : I → ZMod (p^a) × G) (C : Set (ZMod (p^ks.length) × G))
    (hC : ∀ f : ℕ → ℕ → ℕ, Tiles (fun i => shifted p a ks f (A i)) C) :
    Tiles A (liftComplement (compress p a ks) C) := by
  apply (lift_iff A _ C).mpr
  intro t
  let f (k u : ℕ) := (u + (-t.1).val) / p^k
  have he (i : I) : -compress p a ks (A i - t) =
      ((0, t.2) : ZMod (p^ks.length) × G) - shifted p a ks f (A i) := by
    apply Prod.ext
    · simp only [compress, shifted, Prod.fst_neg, Prod.fst_sub, zero_sub]
      rw [sub_eq_add_neg]
      congr 2
      apply pack_congr
      exact fun k h => digit_add hp k (hk k h) (A i).1 (-t.1)
    · simp [compress, shifted]
  simp_rw [he]
  exact hC f (0, t.2)

end Digits

#print axioms tiles_iff_bijective
#print axioms lift_iff
#print axioms lift_common
#print axioms lift_spectral
#print axioms digit_add
#print axioms lift_digits
end Fuglede.Digits


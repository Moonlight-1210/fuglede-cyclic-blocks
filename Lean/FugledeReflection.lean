import FugledeSwitch
import FugledeDigitsRecovery

/-! Lifting pure and mixed Fourier zeros through prefix-dependent shifts.
Digit positions are zero-based. The transverse weights may be arbitrary. -/
noncomputable section
open Finset Fuglede.Digits
namespace Fuglede.Switch

variable {R p : ℕ} {X : Type*} [Fintype X]

def pre (p k : ℕ) (x : Fin R) : Fin R :=
  ⟨x.val % p^k, lt_of_le_of_lt (Nat.mod_le _ _) x.isLt⟩

theorem pre_pre {i j : ℕ} (h : i ≤ j) (x : Fin R) :
    pre p i (pre p j x) = pre p i x := by
  apply Fin.ext
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)

theorem digit_pre {i j : ℕ} (h : i < j) (x : Fin R) :
    digit p i (pre p j x).val = digit p i x.val := by
  simp only [digit,pre,← Nat.mod_mul_right_div_self,← pow_succ]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)]

/-- The k-th retained digit came from position L k. -/
def packed (p : ℕ) (L : ℕ → ℕ) (f : Choice (Fin R)) (n : ℕ) (x : Fin R) : ℕ :=
  ∑ i ∈ range n, p^i * ((digit p (L i) x.val + (f i (pre p (L i) x)).toNat) % p)

theorem packed_pre {L : ℕ → ℕ} (hL : StrictMono L) (f : Choice (Fin R)) (k : ℕ)
    (x : Fin R) : packed p L f k (pre p (L k) x) = packed p L f k x := by
  apply sum_congr rfl
  intro i hi
  have h := hL (mem_range.mp hi)
  rw [pre_pre h.le,digit_pre h]

def tree (hp : p.Prime) (L : ℕ → ℕ) (R : ℕ) : Scheme (Fin R) where
  root _ := root p 1
  sep _ := (root_primitive hp.pos 1).ne_one (by simpa using hp.one_lt)
  lower f k u := root p (k+1) ^ packed p L f k u
  nz _ k _ := pow_ne_zero _ ((root_primitive hp.pos (k+1)).ne_zero (pow_ne_zero _ hp.ne_zero))
  past := by
    intro f g k h
    funext u
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [h i (mem_range.mp hi)]

/-- Conditional sums at the *original* parents. -/
def coefficient (p : ℕ) (L : ℕ → ℕ) (A : X → Fin R) (w : X → ℂ)
    (k : ℕ) (u : Fin R) : ℂ :=
  ∑ x ∈ univ.filter (fun x => pre p (L k) (A x) = u),
    root p 1 ^ digit p (L k) (A x).val * w x

def compressed (p : ℕ) (L : ℕ → ℕ) (A : X → Fin R) (w : X → ℂ)
    (f : Choice (Fin R)) (k : ℕ) : ℂ :=
  ∑ x, root p (k+1) ^ packed p L f (k+1) (A x) * w x

def original (p : ℕ) (A : X → Fin R) (w : X → ℂ) (k : ℕ) : ℂ :=
  ∑ x, root p (k+1) ^ (A x).val * w x

theorem collect (p : ℕ) (L : ℕ → ℕ) (A : X → Fin R) (w : X → ℂ)
    (k : ℕ) (a : Fin R → ℂ) :
    ∑ u, a u * coefficient p L A w k u =
    ∑ x, a (pre p (L k) (A x)) * (root p 1 ^ digit p (L k) (A x).val * w x) := by
  simp only [coefficient,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp

theorem root_digit (hp : p.Prime) (k i : ℕ) :
    root p (k+1) ^ (p^k * (i%p)) = root p 1 ^ i := by
  have he := (root_primitive hp.pos 1).pow_eq_one
  rw [pow_one] at he
  rw [pow_mul, Nat.add_comm k 1, root_lower hp.pos, ← pow_eq_pow_mod i he]

theorem compressed_eq (hp : p.Prime) {L : ℕ → ℕ} (hL : StrictMono L) (A : X → Fin R)
    (w : X → ℂ) (f : Choice (Fin R)) (k : ℕ) :
    compressed p L A w f k = test (tree hp L R) (coefficient p L A w) f k := by
  unfold test compressed
  rw [collect]
  apply Fintype.sum_congr
  intro x
  simp only [tree,packed_pre hL]
  have he : packed p L f (k+1) (A x) = packed p L f k (A x) +
      p^k * ((digit p (L k) (A x).val + (f k (pre p (L k) (A x))).toNat) % p) :=
    sum_range_succ _ _
  rw [he,pow_add,root_digit hp,pow_add]
  cases f k (pre p (L k) (A x)) <;> simp <;> ring

theorem original_eq (hp : p.Prime) (L : ℕ → ℕ) (A : X → Fin R)
    (w : X → ℂ) (k : ℕ) :
    original p A w (L k) =
      ∑ u : Fin R, root p (L k+1) ^ u.val * coefficient p L A w k u := by
  rw [collect]
  apply Fintype.sum_congr
  intro x
  have he : root p (L k+1) ^ (A x).val =
      root p (L k+1) ^ (pre p (L k) (A x)).val * root p 1 ^ digit p (L k) (A x).val := by
    simp only [digit,pre]
    have ht : root p 1 ^ p = 1 := by simpa using (root_primitive hp.pos 1).pow_eq_one
    rw [← pow_eq_pow_mod _ ht,← root_digit hp (L k)]
    rw [← pow_add]
    rw [← Nat.mod_mul_right_div_self, ← pow_succ]
    rw [show (A x).val % p ^ L k = (A x).val % p^(L k+1) % p ^ L k from
      (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (Nat.le_succ _))).symm]
    rw [Nat.mod_add_div, ← pow_eq_pow_mod _ (root_primitive hp.pos _).pow_eq_one]
  rw [he,mul_assoc]

#print axioms original_eq
#print axioms compressed_eq

/-- Every bit assignment gives at least e pure zeros. The witness produced
here is one *fixed* set of forced zeros across every bit assignment. -/
theorem reflect_quota (hp : p.Prime) {L : ℕ → ℕ} (hL : StrictMono L) (A : X → Fin R)
    (n e : ℕ)
    (hquota : ∀ f : Choice (Fin R), ∃ T : Finset ℕ, e ≤ T.card ∧
      ∀ k ∈ T, k < n ∧ compressed p L A (fun _ => 1) f k = 0) :
    ∃ T : Finset ℕ, e ≤ (T.image L).card ∧ ∀ k ∈ T, k < n ∧
      (∀ u, coefficient p L A (fun _ => 1) k u = 0) ∧
      original p A (fun _ => 1) (L k) = 0 ∧
      (∀ g, compressed p L A (fun _ => 1) g k = 0) := by
  let W := coefficient p L A (fun _ => 1)
  obtain ⟨f,hf⟩ := exact_pattern (tree hp L R) W n
  obtain ⟨T,ht,hT⟩ := hquota f
  refine ⟨T, by rwa [card_image_of_injective _ hL.injective], ?_⟩
  intro k hk
  obtain ⟨hk',he⟩ := hT k hk
  rw [compressed_eq hp hL] at he
  have hw := (hf k hk').mp he
  refine ⟨hk',hw,?_,?_⟩
  · rw [original_eq hp L]
    unfold W at hw
    simp [hw]
  · intro g
    rw [compressed_eq hp hL]
    exact forced _ _ _ hw g

/-- A transverse character can be included with no assumptions on its order.
It suffices to know mixed vanishing for the compressed lists. -/
theorem reflect_mixed (hp : p.Prime) {L : ℕ → ℕ} (hL : StrictMono L) (A : X → Fin R)
    (k : ℕ) (w : X → ℂ) (hz : ∀ u, coefficient p L A (fun _ => 1) k u = 0)
    (hmix : ∀ g, compressed p L A (fun _ => 1) g k = 0 → compressed p L A w g k = 0) :
    original p A w (L k) = 0 := by
  rw [original_eq hp L]
  apply mixed (tree hp L R) _ _ _ hz
  intro g
  simpa only [compressed_eq hp hL] using hmix g

#print axioms reflect_quota
#print axioms reflect_mixed
end Fuglede.Switch

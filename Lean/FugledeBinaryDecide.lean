import FugledeBinaryDifference

/-! Finite tests for spectral rows, pure orders, and mixed orders. -/
namespace Fuglede.Exact
open Fuglede.Digits Fuglede.Cyclic Fuglede.Global Finset

variable {X : Type*} [Fintype X] {A B : X → ℕ} {N p k : ℕ} {s : Finset ℕ} {f : ℕ → ℕ}

def checkZero (N : ℕ) (A : X → ℕ) (p k : ℕ) : Bool :=
  decide (p.Prime ∧ p^(k+1) ∣ N) && check (p^(k+1)) A

theorem checkZero_iff : checkZero N A p k = true ↔ Global.Zero N A p k := by
  rw [checkZero,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,hd⟩,h⟩
    exact ⟨hp,hd,(check_iff (pow_pos hp.pos _) (root_primitive hp.pos _)).mp h⟩
  · rintro ⟨hp,hd,h⟩
    exact ⟨⟨hp,hd⟩,(check_iff (pow_pos hp.pos _) (root_primitive hp.pos _)).mpr h⟩

def checkMixed (A : X → ℕ) (s : Finset ℕ) (f : ℕ → ℕ) : Bool :=
  check (∏ p ∈ s, p ^ (f p + 1)) A

theorem checkMixed_iff (hs : ∀ p ∈ s, p.Prime) :
    checkMixed A s f = true ↔ ∑ i, weight A s f i = 0 := by
  have hn : 0 < ∏ p ∈ s, p ^ (f p + 1) := prod_pos fun p h => pow_pos (hs p h).pos _
  rw [checkMixed,check_iff hn (primitive_product s (fun p => f p + 1) hs)]
  simp only [weight,phase,prod_pow]

def delta (N x y : ℕ) := x%N + N - y%N

def checkRows [DecidableEq X] (N : ℕ) (A B : X → ℕ) : Bool :=
  decide (∀ i j : X, i ≠ j → check (N / N.gcd (delta N (A i) (A j))) B = true)

theorem checkRows_iff [DecidableEq X] (hn : 0 < N) :
    checkRows N A B = true ↔ rows (standard N) A B := by
  rw [checkRows,decide_eq_true_eq,rows]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
  let z := standard N
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp _ hn.ne'
  let c := delta N (A i) (A j)
  have hj := Nat.mod_lt (A j) hn
  have he : c + A j % N = A i % N + N := by unfold c delta; omega
  have hc : c ≠ 0 := by unfold c delta; omega
  have hk : 0 < N / N.gcd c :=
    Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hn)
  have hprim : IsPrimitiveRoot (z^c) (N / N.gcd c) := by
    simpa only [orderOf_pow' z hc, ← hz.eq_orderOf] using IsPrimitiveRoot.orderOf (z^c)
  have hh (x : ℕ) : (z ^ A i)^x / (z ^ A j)^x = (z^c)^x := by
    rw [← div_pow]
    congr 1
    apply (div_eq_iff (pow_ne_zero _ (hz.ne_zero hn.ne'))).mpr
    rw [pow_eq_pow_mod (A j) hz.pow_eq_one, ← pow_add, he, pow_add, hz.pow_eq_one, mul_one,
      ← pow_eq_pow_mod _ hz.pow_eq_one]
  change check (N / N.gcd c) B = true ↔ ∑ y, (z^A i)^B y / (z^A j)^B y = 0
  simp_rw [hh]
  exact check_iff hk hprim

#print axioms checkRows_iff
#print axioms checkZero_iff
#print axioms checkMixed_iff
end Fuglede.Exact

import FugledeDigitsMasks
import FugledeDigitsLift
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
Exact character recovery. A row digit may be translated separately at each
prefix. The opposite column digits are packed in reverse order.
-/
noncomputable section
namespace Fuglede.Digits
open Matrix Finset
open scoped ComplexConjugate

variable {p : ℕ}

def root (p a : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / ↑(p^a : ℕ))

theorem root_primitive (hp : 0 < p) (a : ℕ) :
    IsPrimitiveRoot (root p a) (p^a) :=
  Complex.isPrimitiveRoot_exp _ (pow_ne_zero _ hp.ne')

theorem root_unit (hp : 0 < p) (a t : ℕ) :
    root p a ^ t * conj (root p a ^ t) = 1 := by
  rw [Complex.mul_conj', norm_pow, (root_primitive hp a).norm'_eq_one
    (pow_ne_zero _ hp.ne')]
  simp

theorem root_lower (hp : 0 < p) (a b : ℕ) :
    root p (a+b) ^ (p^b) = root p a := by
  have hp' : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  unfold root
  rw [← Complex.exp_nat_mul, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  congr 1
  field_simp

def rpack (p : ℕ) (y : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => p^ks.length * y k + rpack p y ks

theorem rpack_congr (p : ℕ) (ks : List ℕ) (f g : ℕ → ℕ)
    (h : ∀ k ∈ ks, f k = g k) : rpack p f ks = rpack p g ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [rpack, rpack, h k (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem peel (hp : 0 < p) (x y : ℕ → ℕ) (k : ℕ) (ks : List ℕ) :
    root p (k::ks).length ^ (pack p x (k::ks) * rpack p y (k::ks)) =
      root p (ks.length+1) ^ (x k * rpack p y (k::ks)) *
      root p ks.length ^ (pack p x ks * rpack p y ks) := by
  have hr := root_lower hp ks.length 1
  rw [pow_one] at hr
  rw [List.length_cons, pack, add_mul, pow_add, mul_assoc p, pow_mul _ p, hr]
  congr 1
  rw [rpack, mul_add, ← mul_assoc, mul_comm (pack p x ks), mul_assoc, pow_add,
      pow_mul _ (p ^ ks.length), (root_primitive hp ks.length).pow_eq_one, one_pow, one_mul]

/-- The future column digits are all contained in the original column
parent. The new modulus depends only on how many positions remain. -/
def localMask (p n w t : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j => root p (n+1) ^ (((i.val+t)%p) * (p^n * j.val + w))

theorem local_flat (hp : 0 < p) (n w t : ℕ) : Flat (localMask p n w t) :=
  fun _ _ => root_unit hp _ _

theorem local_unitary (hp : 0 < p) (n w t : ℕ) :
    localMask p n w t * (localMask p n w t)ᴴ =
      (Fintype.card (Fin p):ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ) := by
  let z := root p 1
  let a (i : Fin p) := root p (n+1) ^ (((i.val+t)%p) * w)
  let b (i : Fin p) := z ^ ((i.val+t)%p)
  have hprim : IsPrimitiveRoot z p := by
    simpa only [pow_one] using root_primitive hp 1
  have he (i j : Fin p) : localMask p n w t i j = b i ^ j.val * a i := by
    unfold localMask b a z
    rw [Matrix.of_apply, mul_add, pow_add, mul_left_comm _ (p^n), pow_mul _ (p^n),
      Nat.add_comm n 1, root_lower hp, pow_mul]
  have hpw (i : Fin p) : b i ^ p = 1 := by
    unfold b
    rw [← pow_mul, pow_mul', hprim.pow_eq_one, one_pow]
  have hinj : Function.Injective b := by
    intro i j hij
    have hi : b i = z^i.val * z^t := by
      rw [← pow_add, pow_eq_pow_mod _ hprim.pow_eq_one]
    have hj : b j = z^j.val * z^t := by
      rw [← pow_add, pow_eq_pow_mod _ hprim.pow_eq_one]
    rw [hi,hj] at hij
    exact Fin.ext (hprim.pow_inj i.isLt j.isLt
      (mul_right_cancel₀ (pow_ne_zero _ (hprim.ne_zero hp.ne')) hij))
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.conjTranspose_apply, Complex.star_def, local_flat hp n w t i, sum_const,
      card_univ, nsmul_eq_mul, ↓reduceIte]
  rw [if_neg hij,mul_zero]
  let c := b i * conj (b j)
  have hc : c ≠ 1 := by
    intro e
    have hj : b j * conj (b j) = 1 := root_unit hp 1 _
    exact hij (hinj (mul_right_cancel₀ (right_ne_zero_of_mul (hj.symm ▸ one_ne_zero :
      b j * conj (b j) ≠ 0)) (e.trans hj.symm)))
  have hc' : c^p = 1 := by rw [show c = _ from rfl, mul_pow, ← map_pow, hpw, hpw, map_one, one_mul]
  have hx (l : Fin p) :
      localMask p n w t i l * (localMask p n w t)ᴴ l j = c ^ l.val * (a i * conj (a j)) := by
    simp only [Matrix.conjTranspose_apply, Complex.star_def, he, c, map_mul, map_pow, mul_pow]
    ring
  simp_rw [hx]
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun l => c ^ l) p, geom_sum_eq hc, hc',
      sub_self, zero_div, zero_mul]

#print axioms peel
#print axioms local_unitary
end Fuglede.Digits


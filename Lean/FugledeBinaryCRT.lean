import FugledeDigitsOdd

/-! CRT realization of a compressed orthogonal matrix as a cyclic spectral pair. -/
namespace Fuglede.Binary
open Fuglede.Digits Fuglede.Cyclic Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]
  {p n w : ℕ} {A b y : X → ℕ} {T : Matrix X X ℂ}

private theorem phase_congr {m r s : ℕ} (hm : 0 < m) (h : r ≡ s [MOD m]) :
    standard m ^ r = standard m ^ s := by
  have hz : IsPrimitiveRoot (standard m) m := Complex.isPrimitiveRoot_exp _ hm.ne'
  rw [pow_eq_pow_mod r hz.pow_eq_one, pow_eq_pow_mod s hz.pow_eq_one, show r%m=s%m from h]

theorem crt_rows (hp : p.Prime) (hw : ¬p ∣ w) (V : X → Fin (p^n))
    (ht : ∀ i j, T i j = (standard w)^(A i * b j))
    (hu : Orth (kernel p n T (Fin.val ∘ V) y)) :
    ∃ U D : X → ℕ, (∀ i, U i < p^n*w) ∧ (∀ i, U i ≡ A i [MOD w]) ∧
      (∀ i, U i ≡ (V i).val [MOD p^n]) ∧ rows (standard (p^n*w)) U D := by
  have hw' : 0 < w := Nat.pos_of_ne_zero (fun h => hw (h.symm ▸ dvd_zero _))
  have hp' : 0 < p^n := pow_pos hp.pos _
  have hc := (hp.coprime_iff_not_dvd.mpr hw).pow_left n
  let U := fun i => (Nat.chineseRemainder hc (V i).val (A i)).val
  let D := fun j => p^n * b j + w * y j
  have hv (i : X) : U i ≡ (V i).val [MOD p^n] :=
    (Nat.chineseRemainder hc _ _).property.1
  have ha (i : X) : U i ≡ A i [MOD w] :=
    (Nat.chineseRemainder hc _ _).property.2
  refine ⟨U,D,fun _ => Nat.chineseRemainder_lt_mul hc _ _ hp'.ne' hw'.ne',ha,hv,?_⟩
  refine orth_rows (Nat.mul_pos hp' hw') _ ?_ hu
  intro i j
  have hroot : standard (p^n*w) ^ (p^n) = standard w := by
    rw [Nat.mul_comm,standard_pow hw' hp']
  have he : U i * D j = p^n*(U i*b j) + w*(U i*y j) := by unfold D; ring
  rw [he,pow_add,pow_mul (standard _) (p^n),pow_mul (standard _) w,hroot,
    standard_pow hp' hw',phase_congr hw' ((ha i).mul_right _),
    phase_congr hp' ((hv i).mul_right _)]
  simp only [kernel, Matrix.of_apply, ht, Function.comp_apply]
  rfl

#print axioms crt_rows
end Fuglede.Binary

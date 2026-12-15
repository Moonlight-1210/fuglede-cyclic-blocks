import FugledeEnumerate
import FugledeBinaryDecide

/-! An exact Boolean test at fixed cardinality. The naive full scan
is a decidability result and has prohibitive cost at large moduli. -/
namespace Fuglede.Exact
open Global Cyclic Digits

variable {X : Type*} [Fintype X] {N : ℕ} {A B : X → ℕ}

def checkCM (N : ℕ) (A : X → ℕ) : Bool :=
  tally (Fintype.card X) N (checkZero N A) && cross N (checkZero N A) (checkMixed A)

theorem checkCM_iff (hn : 0 < N) (hm : Fintype.card X ≠ 0) :
    checkCM N A = true ↔ CM N A := by
  rw [checkCM,Bool.and_eq_true]
  exact and_congr (tally_iff hn hm (fun _ _ => checkZero_iff))
    (cross_iff hn (fun _ _ => checkZero_iff) (fun _ _ => checkMixed_iff))

def solve (m : ℕ) : Bool := scan (Fin m) (modulus m) (checkRows (modulus m)) (checkCM (modulus m))

theorem solve_iff {m : ℕ} (hm : m ≠ 0) :
    solve m = true ↔ ∀ N : ℕ, 0 < N → Test (Fin m) N := by
  have hm' : Fintype.card (Fin m) ≠ 0 := by simpa
  rw [fixed_cardinality hm',Fintype.card_fin]
  exact scan_iff (fun _ _ => checkRows_iff (modulus_pos _))
    (fun _ => checkCM_iff (modulus_pos _) hm')

theorem solve_tiles {m : ℕ} (hm : m ≠ 0) (hc : solve m = true) [NeZero N]
    (A B : Fin m → ℕ) (hA : ∀ i, A i < N) (hr : rows (standard N) A B) :
    ∃ T : Set (ZMod N), Function.Bijective (fun z : Fin m × T => (A z.1 : ZMod N) + z.2.val) := by
  have hn := NeZero.pos N
  have h := ((solve_iff hm).mp hc N hn).apply hn hA hr
  obtain ⟨T,hT⟩ := h.tile (by simpa)
  exact ⟨T,(tiles_iff_bijective _ _).mp hT⟩

theorem failure {m : ℕ} (hm : m ≠ 0) (hc : solve m = false) :
    ∃ A B : Fin m → ℕ, (∀ i, A i < modulus m) ∧ (∀ j, B j < modulus m) ∧
      rows (standard (modulus m)) A B ∧ ¬ CM (modulus m) A := by
  have hm' : Fintype.card (Fin m) ≠ 0 := by simpa
  have h : ¬ Test (Fin m) (modulus m) := by
    intro ht
    have hz := (fixed_cardinality hm').mpr (by simpa using ht)
    exact Bool.false_ne_true (hc.symm.trans ((solve_iff hm).mpr hz))
  unfold Test at h
  push Not at h
  exact h

#print axioms checkCM_iff
#print axioms solve_iff
#print axioms solve_tiles
#print axioms failure
end Fuglede.Exact

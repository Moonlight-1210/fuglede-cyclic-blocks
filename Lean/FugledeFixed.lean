import FugledeEmbed
import FugledeBinaryBound

/-! A single explicit cyclic modulus for the CM tests at a given cardinality. -/
open Fuglede.Width
namespace Fuglede.Global

def modulus (m : ℕ) := conductor m (fun p => cap p m)

theorem modulus_pos (m : ℕ) : 0 < modulus m := conductor_pos ..

/-- This equivalence involves no hypotheses on zero sets or the group order. -/
theorem fixed_cardinality {X : Type*} [Fintype X] (hm : Fintype.card X ≠ 0) :
    (∀ N : ℕ, 0 < N → Test X N) ↔ Test X (modulus (Fintype.card X)) :=
  one_test hm (Binary.trial hm) (fun _ => Binary.cap_zero)

/-- A counterexample, if any, occurs at the specified single modulus. -/
theorem obstruction {X : Type*} [Fintype X] (hm : Fintype.card X ≠ 0)
    {N : ℕ} (hn : 0 < N) (h : ¬ Test X N) :
    ¬ Test X (modulus (Fintype.card X)) :=
  fun ht => h ((fixed_cardinality hm).mpr ht _ hn)

#print axioms fixed_cardinality
#print axioms obstruction
end Fuglede.Global

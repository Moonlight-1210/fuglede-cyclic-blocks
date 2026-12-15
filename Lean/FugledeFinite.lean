import FugledeGlobal
import FugledeDigitsOdd

/-! A bound on the conductor of a counterexample of fixed cardinality. -/
noncomputable section
open Finset Fuglede.Digits Fuglede.Cyclic Fuglede.Switch
namespace Fuglede.Global

variable {X : Type*} [Fintype X] {A U B : X → ℕ} {N p a w q k n : ℕ}

/-- A short list has the same transverse data, and the selected
prime-power and mixed tests reflect back to the initial list. -/
def Trial (X : Type*) [Fintype X] (b : ℕ → ℕ) : Prop :=
  ∀ {N p a w : ℕ} {A B : X → ℕ} (hp : p.Prime), 0 < N → N = p^a*w → ¬p ∣ w →
    (∀ i, A i < N) → rows (standard N) A B → ∀ W : Set (X → ℂ),
    ∃ n ≤ b p, ∃ (V : X → Fin (p^n)) (U D : X → ℕ), (∀ i, U i < p^n*w) ∧
      (∀ i, U i ≡ A i [MOD w]) ∧ (∀ i, U i ≡ (V i).val [MOD p^n]) ∧
      rows (standard (p^n*w)) U D ∧ (RowsCM p n V W → RowsCM p a (residues hp.pos a A) W)

def Test (X : Type*) [Fintype X] (N : ℕ) : Prop :=
  ∀ (A B : X → ℕ), (∀ i, A i < N) → (∀ j, B j < N) → rows (standard N) A B → CM N A

theorem Test.apply (hn : 0 < N) (ht : Test X N) (ha : ∀ i, A i < N)
    (hr : rows (standard N) A B) : CM N A := by
  apply ht A (fun j => B j % N) ha (fun _ => Nat.mod_lt _ hn)
  exact rows_scale hn (m:=1) Nat.one_pos (Nat.coprime_one_left _)
    (fun _ => Nat.ModEq.refl _) (fun j => by simp [Nat.ModEq]) hr

def conductor (m : ℕ) (b : ℕ → ℕ) : ℕ :=
  ∏ p ∈ (2*m).primeFactors, p ^ b p

theorem conductor_pos (m : ℕ) (b : ℕ → ℕ) : 0 < conductor m b :=
  prod_pos fun _ h => pow_pos (Nat.mem_primeFactors.mp h).1.pos _

theorem bounded_dvd {b : ℕ → ℕ} {m : ℕ} (hm : m ≠ 0) (hn : 0 < N)
    (hs : ∀ p : ℕ, p.Prime → ¬p ∣ 2*m → b p = 0)
    (hb : ∀ p : ℕ, p.Prime → N.factorization p ≤ b p) :
    N ∣ conductor m b := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p a hp hd
  have hu := (Nat.factorization_le_iff_dvd (pow_ne_zero a hp.ne_zero) hn.ne').mpr hd p
  rw [Nat.factorization_pow,hp.factorization] at hu
  have h : a ≤ b p := le_trans (by simpa using hu : a ≤ N.factorization p) (hb p hp)
  by_cases ht : p ∣ 2*m
  · exact dvd_trans (Nat.pow_dvd_pow p h)
      (dvd_prod_of_mem (fun q => q ^ b q) (Nat.mem_primeFactors.mpr
        ⟨hp,ht,mul_ne_zero (by decide) hm⟩))
  · rw [hs p hp ht] at h
    rw [show a = 0 by omega,pow_zero]
    exact one_dvd _

theorem finite_test {b : ℕ → ℕ} (hm : Fintype.card X ≠ 0) (hc : Trial X b)
    (hs : ∀ p : ℕ, p.Prime → ¬p ∣ 2 * Fintype.card X → b p = 0) :
    (∀ N : ℕ, 0 < N → Test X N) ↔
    (∀ N : ℕ, N ∣ conductor (Fintype.card X) b → Test X N) := by
  refine ⟨fun h N hd => h N (Nat.pos_of_dvd_of_pos hd (conductor_pos ..)),?_⟩
  intro h N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hn
    by_cases hb : ∀ p : ℕ, p.Prime → N.factorization p ≤ b p
    · exact h N (bounded_dvd hm hn hs hb)
    push Not at hb
    obtain ⟨p,hp,hp'⟩ := hb
    let a := N.factorization p
    let w := N / p^a
    have hw : ¬p ∣ w := Nat.not_dvd_ordCompl hp hn.ne'
    have hw' : 0 < w := Nat.ordCompl_pos _ hn.ne'
    have he : N = p^a*w := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
    intro A B ha _ hr
    obtain ⟨n,hb',V,U,D,hu,ht,hv,hrow,hf⟩ := hc hp hn he hw ha hr (tests p w A)
    have hlt : p^n*w < N := by
      rw [he]
      exact Nat.mul_lt_mul_of_pos_right (pow_right_strictMono₀ hp.one_lt (hb'.trans_lt hp')) hw'
    have hpos := Nat.mul_pos (pow_pos hp.pos n) hw'
    have hshort := (ih _ hlt hpos).apply hpos hu hrow
    obtain ⟨hs',hm'⟩ := (split hp hw ht hv).mp hshort
    rw [he]
    apply (split hp hw (fun i => Nat.ModEq.refl (A i))
      (V:=residues hp.pos a A) (fun i => by simp [Nat.ModEq,residues])).mpr
    exact ⟨hs',hf hm'⟩

#print axioms finite_test
end Fuglede.Global

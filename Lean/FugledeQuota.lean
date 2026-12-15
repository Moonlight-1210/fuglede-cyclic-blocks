import FugledeReflection
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.Nat.Factorization.Basic

/-! A quota at all two-choice compressions forces the exact pattern at
every original and compressed pure order, and transfers mixed zeros. -/
open Finset Polynomial Fuglede.Digits
namespace Fuglede.Switch

variable {p : ℕ}

theorem zeros_divide (hp : p.Prime) (s : Finset ℕ) (F : ℤ[X])
    (hz : ∀ k ∈ s, aeval (root p (k+1)) F = 0) :
    (p:ℤ)^s.card ∣ F.eval 1 := by
  let : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | @insert k s hk ih =>
    have hroot := root_primitive hp.pos (k+1)
    have hn := pow_pos hp.pos (k+1)
    have hd : cyclotomic (p^(k+1)) ℤ ∣ F := by
      rw [cyclotomic_eq_minpoly hroot hn]
      exact minpoly.isIntegrallyClosed_dvd (hroot.isIntegral hn) (hz k (mem_insert_self ..))
    obtain ⟨Q,rfl⟩ := hd
    have hQ : ∀ j ∈ s, aeval (root p (j+1)) Q = 0 := by
      intro j hj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      have h0 := hz j (mem_insert_of_mem hj)
      rw [map_mul] at h0
      apply (mul_eq_zero.mp h0).resolve_left
      intro he
      have hh : IsPrimitiveRoot (root p (j+1)) (p^(k+1)) := by
        apply (isRoot_cyclotomic_iff_charZero hn).mp
        simpa [aeval_def, eval₂_eq_eval_map, IsRoot.def] using he
      have hc := (root_primitive hp.pos (j+1)).eq_orderOf.trans hh.eq_orderOf.symm
      exact hjk (Nat.succ.inj ((pow_right_strictMono₀ hp.one_lt).injective hc))
    rw [card_insert_of_notMem hk,pow_succ',eval_mul,eval_one_cyclotomic_prime_pow]
    exact mul_dvd_mul_left _ (ih Q hQ)

variable {R : ℕ} {I : Type*} [Fintype I]

theorem quota_bound (hp : p.Prime) (hm : Fintype.card I ≠ 0) (a : I → ℕ)
    (s : Finset ℕ) (hz : ∀ k ∈ s, ∑ i, root p (k+1) ^ a i = 0) :
    s.card ≤ (Fintype.card I).factorization p := by
  have he := zeros_divide hp s (∑ i, (X : ℤ[X]) ^ a i) (by
    intro k hk
    simpa using hz k hk)
  have hd : p ^ s.card ∣ Fintype.card I := by
    simp only [eval_finsetSum,eval_pow,eval_X,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
    exact_mod_cast he
  have hh := ((Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hm).mpr hd) p
  simpa [Nat.factorization_pow, Finsupp.smul_apply,smul_eq_mul,hp.factorization_self] using hh

theorem packed_sum (hn : 0 < p) (L : ℕ → ℕ) (f : Choice (Fin R)) (x : Fin R)
    (k n : ℕ) (hk : k < n) :
    root p (k+1) ^ packed p L f n x = root p (k+1) ^ packed p L f (k+1) x := by
  induction n, hk using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have he : ∀ a : ℕ, root p (k+1) ^ (p^n * a) = 1 := by
      intro a
      exact ((root_primitive hn _).pow_eq_one_iff_dvd _).mpr
        (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p h) a)
    unfold packed at *
    rw [sum_range_succ,pow_add,he,mul_one,ih]

variable {L : ℕ → ℕ} {A : I → Fin R} {n : ℕ}

/-- The quota at all compressed lists. This premise does not postulate a
shared complement, equality of the zero sets or a matching on the dual. -/
def Quota (p : ℕ) (L : ℕ → ℕ) (A : I → Fin R) (n : ℕ) : Prop :=
  ∀ f : Choice (Fin R), ∃ T : Finset ℕ, (Fintype.card I).factorization p ≤ T.card ∧
    ∀ k ∈ T, k < n ∧ compressed p L A (fun _ => 1) f k = 0

theorem exact_zeros (hp : p.Prime) (hm : Fintype.card I ≠ 0)
    (hL : StrictMono L) (hq : Quota p L A n) :
    ∃ T : Finset ℕ, T.card = (Fintype.card I).factorization p ∧
      (∀ k ∈ T, k < n ∧ ∀ u, coefficient p L A (fun _ => 1) k u = 0) ∧
      (∀ k, original p A (fun _ => 1) k = 0 ↔ k ∈ T.image L) ∧
      (∀ f k, k < n → (compressed p L A (fun _ => 1) f k = 0 ↔ k ∈ T)) := by
  classical
  obtain ⟨T,ht,hT⟩ := reflect_quota hp hL A n _ hq
  have ho : ∀ i ∈ T.image L, original p A (fun _ => 1) i = 0 := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact (hT k hk).2.2.1
  have hb (s : Finset ℕ) (hs : ∀ k ∈ s, original p A (fun _ => 1) k = 0) :
      s.card ≤ (Fintype.card I).factorization p :=
    quota_bound hp hm (fun x => (A x).val) s (fun k hk => by simpa [original] using hs k hk)
  have he := le_antisymm (hb _ ho) ht
  have he' := he
  rw [card_image_of_injective _ hL.injective] at he'
  refine ⟨T,he',fun k hk => ⟨(hT k hk).1,(hT k hk).2.1⟩,?_,?_⟩
  · intro k
    refine ⟨fun hk => ?_,ho k⟩
    by_contra hn
    have hu := hb (insert k (T.image L)) (by
      intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact hk
      · exact ho _ h)
    rw [card_insert_of_notMem hn,he] at hu
    omega
  · intro f k hk
    refine ⟨fun hz => ?_,fun h => (hT k h).2.2.2 f⟩
    by_contra hn
    have hu := quota_bound hp hm (fun i => packed p L f n (A i)) (insert k T) (by
      intro j hj
      have hw : j < n ∧ compressed p L A (fun _ => 1) f j = 0 := by
        rcases mem_insert.mp hj with rfl | h
        · exact ⟨hk,hz⟩
        · exact ⟨(hT _ h).1,(hT _ h).2.2.2 f⟩
      simp_rw [packed_sum hp.pos L f _ j n hw.1]
      simpa [compressed] using hw.2)
    rw [card_insert_of_notMem hn,he'] at hu
    omega

#print axioms zeros_divide
#print axioms exact_zeros

/-- Reflection at arbitrary pure frequencies with arbitrary simultaneous
transverse tests. The output is indexed by original positions. -/
theorem reflect_all (hp : p.Prime) (hm : Fintype.card I ≠ 0)
    (hL : StrictMono L) (hq : Quota p L A n)
    (w : I → ℂ)
    (hmix : ∀ f k, k < n → compressed p L A (fun _ => 1) f k = 0 →
        compressed p L A w f k = 0)
    (i : ℕ) (hi : original p A (fun _ => 1) i = 0) :
    original p A w i = 0 := by
  obtain ⟨T,_,ht,ho,_⟩ := exact_zeros hp hm hL hq
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ((ho i).mp hi)
  exact reflect_mixed hp hL A k w (ht k hk).2 (fun g => hmix g k (ht k hk).1)

#print axioms reflect_all
end Fuglede.Switch

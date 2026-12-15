import FugledeBlocksTheorem

/-!
Deleting an arbitrary odd direct factor prime to the cardinality.
The retained primal and dual lists are the actual residue lists.
-/
namespace Fuglede.Digits
open Matrix Fuglede.Cyclic Fuglede.Blocks

variable {X : Type*} [Fintype X] [DecidableEq X]
  {N H K p a w : ℕ} {A B : X → ℕ}

omit [DecidableEq X] in
theorem rows_scale (hn : 0 < N) {m : ℕ} (hm : 0 < m) (hc : m.Coprime N)
    {V W : X → ℕ} (hV : ∀ i, V i ≡ A i [MOD N]) (hW : ∀ j, W j ≡ m * B j [MOD N])
    (hr : rows (standard N) A B) : rows (standard N) V W := by
  let z := standard N
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp _ hn.ne'
  have nz := hz.ne_zero hn.ne'
  intro i j hij
  let c := A i % N + N - A j % N
  have hj := Nat.mod_lt (A j) hn
  have he : c + A j % N = A i % N + N := by unfold c; omega
  have hcp : c ≠ 0 := by unfold c; omega
  have hh (x : ℕ) : (z ^ A i)^x / (z ^ A j)^x = (z^c)^x := by
    rw [← div_pow]
    congr 1
    apply (div_eq_iff (pow_ne_zero _ nz)).mpr
    rw [pow_eq_pow_mod (A j) hz.pow_eq_one, ← pow_add, he, pow_add, hz.pow_eq_one, mul_one,
      ← pow_eq_pow_mod _ hz.pow_eq_one]
  have h := hr i j hij
  change ∑ x, (z^A i)^B x / (z^A j)^B x = 0 at h
  simp_rw [hh] at h
  have ht := transport hn hz B hcp (mul_ne_zero hm.ne' hcp)
    (hc.gcd_mul_left_cancel_right c) h
  rw [← ht]
  apply Fintype.sum_congr
  intro x
  have poweq {r s : ℕ} (heq : r ≡ s [MOD N]) : z^r = z^s := by
    rw [pow_eq_pow_mod r hz.pow_eq_one,pow_eq_pow_mod s hz.pow_eq_one,show r%N = s%N from heq]
  change (z ^ V i)^W x / (z ^ V j)^W x = (z^(m*c))^B x
  rw [poweq (hV i),poweq (hV j),hh,← pow_mul, ← pow_mul z (m*c)]
  apply poweq
  rw [Nat.mul_comm m c,Nat.mul_assoc]
  exact (hW x).mul_left c

omit [DecidableEq X] in
theorem rows_mod (hn : 0 < N) (hr : rows (standard N) A B) :
    rows (standard N) (fun i => A i % N) (fun j => B j % N) :=
  rows_scale hn (m:=1) Nat.one_pos (Nat.coprime_one_left _)
    (fun i => by simp [Nat.ModEq]) (fun j => by simp [Nat.ModEq]) hr

theorem orth_rows (hn : 0 < N) (U : Matrix X X ℂ)
    (he : ∀ i j, U i j = (standard N)^(A i * B j)) (hu : Orth U) :
    rows (standard N) A B := by
  have hz : IsPrimitiveRoot (standard N) N := Complex.isPrimitiveRoot_exp _ hn.ne'
  intro i j hij
  have h := congrArg (fun M : Matrix X X ℂ => M i j) hu
  have hc (x : ℕ) : star ((standard N)^x) = ((standard N)^x)⁻¹ :=
    eq_inv_of_mul_eq_one_right (phase_root hn hz _)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, he,hc, Matrix.smul_apply,
    Matrix.one_apply, if_neg hij, smul_zero] at h
  simpa only [div_eq_mul_inv, pow_mul] using h

theorem odd_prime_power_project (hp : p.Prime) (hbig : 2 < p) (hn : 0 < N)
    (he : N = p^a*w) (hw : ¬ p ∣ w) (hcard : ¬ p ∣ Fintype.card X)
    (hA : ∀ i, A i < N) (hr : rows (standard N) A B) (hm : Fintype.card X ≠ 0) :
    rows (standard w) (fun i => A i % w) (fun j => B j % w) := by
  obtain ⟨R⟩ := cyclic_reduction hp hbig hn he hw hA hr hm
  have hw' : 0 < w := Nat.pos_of_ne_zero (fun h => hw (h.symm ▸ dvd_zero _))
  have h := orth_rows hw' _ R.transverse (R.delete_all hcard)
  apply rows_mod hw'
  exact rows_scale hw' (Nat.pow_pos hp.pos) ((hp.coprime_iff_not_dvd.mpr hw).pow_left a)
    (fun _ => Nat.ModEq.refl _) R.trans h

/-- Simultaneous projection on both sides, with no surviving dual dilation. -/
theorem odd_project (hn : 0 < N) (he : N = H*K) (ho : Odd H) (hc : H.Coprime K)
    (hcard : H.Coprime (Fintype.card X)) (hA : ∀ i, A i < N)
    (hr : rows (standard N) A B) (hm : Fintype.card X ≠ 0) :
    rows (standard K) (fun i => A i % K) (fun j => B j % K) := by
  induction H using Nat.strong_induction_on generalizing N A B with
  | h H ih =>
    by_cases h1 : H = 1
    · rw [h1,one_mul] at he
      subst N
      exact rows_mod hn hr
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    have hb : 2 < p := by
      have hpo := Nat.odd_iff.mp (Odd.of_dvd_nat ho hd)
      have := hp.two_le
      omega
    have h0 : H ≠ 0 := by intro h; rw [he,h,zero_mul] at hn; omega
    let T := H / p^(H.factorization p)
    have ht : T ∣ H := Nat.ordCompl_dvd H p
    have ht' : T < H := lt_of_le_of_ne (Nat.ordCompl_le H p)
      (fun h => Nat.not_dvd_ordCompl hp h0 (show p ∣ T by rw [h]; exact hd))
    have hN : N = p^(H.factorization p) * (T*K) := by
      rw [← Nat.mul_assoc]
      exact he.trans (congrArg (· * K) (Nat.ordProj_mul_ordCompl_eq_self H p).symm)
    have hw : ¬ p ∣ T*K := hp.coprime_iff_not_dvd.mp
      ((Nat.coprime_ordCompl hp h0).mul_right (hc.of_dvd_left hd))
    have hu := odd_prime_power_project hp hb hn hN hw
      (hp.coprime_iff_not_dvd.mp (hcard.of_dvd_left hd)) hA hr hm
    have hpos : 0 < T*K := Nat.pos_of_ne_zero (fun h => hw (h.symm ▸ dvd_zero _))
    have hh := ih T ht' hpos rfl (Odd.of_dvd_nat ho ht) (hc.of_dvd_left ht)
      (hcard.of_dvd_left ht) (fun i => Nat.mod_lt _ hpos) hu
    simpa only [Nat.mod_mod_of_dvd _ (dvd_mul_left K T)] using hh

#print axioms rows_scale
#print axioms odd_prime_power_project
#print axioms odd_project
end Fuglede.Digits


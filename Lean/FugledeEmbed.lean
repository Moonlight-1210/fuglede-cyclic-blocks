import FugledeFinite

/-! Testing one multiple suffices. The embedding in a larger group
preserves the transverse residue and multiplies the p-coordinate by p. -/
open Finset Fuglede.Digits Fuglede.Cyclic Fuglede.Switch
namespace Fuglede.Global
variable {X : Type*} [Fintype X] {N p a w : ℕ} {A B : X → ℕ}

theorem unshift (hp : p.Prime) (hm : Fintype.card X ≠ 0) {W : Set (X → ℂ)}
    (h : RowsCM p (a+1) (residues hp.pos (a+1) (fun i => p*A i)) W) :
    RowsCM p a (residues hp.pos a A) W := by
  let V := residues hp.pos (a+1) (fun i => p*A i)
  have hz : original p V (fun _ => 1) 0 ≠ 0 := by
    have he (i : X) : root p 1 ^ (V i).val = 1 := by
      change root p 1 ^ (p * A i % p^(a+1)) = 1
      rw [Cover.mod_power hp (k:=0) (Nat.succ_pos a),pow_mul]
      have ht := (root_primitive hp.pos 1).pow_eq_one
      rw [pow_one] at ht
      rw [ht,one_pow]
    simp only [original, he, mul_one, sum_const, card_univ, nsmul_eq_mul]
    exact Nat.cast_ne_zero.mpr hm
  have he (v : X → ℂ) (k : ℕ) (hk : k < a) :
      original p V v (k+1) = original p (residues hp.pos a A) v k := by
    have ht := root_lower hp.pos (k+1) 1
    rw [pow_one] at ht
    apply sum_congr rfl
    intro i _
    simp only [V,residues,Cover.mod_power hp (Nat.succ_lt_succ hk),
      Cover.mod_power hp hk,pow_mul,ht]
  obtain ⟨⟨T,ht,hT⟩,hw⟩ := h
  have hpos (k : ℕ) (hk : k ∈ T) : 0 < k :=
    Nat.pos_of_ne_zero fun e => hz (e ▸ (hT k hk).2)
  refine ⟨⟨T.image (fun k => k-1),?_,?_⟩,?_⟩
  · rw [card_image_of_injOn,ht]
    intro i hi j hj hij
    have := hpos i hi
    have := hpos j hj
    change i-1 = j-1 at hij
    omega
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have hlt := (hT i hi).1
    have := hpos i hi
    have hk : i-1 < a := by omega
    exact ⟨hk,by rw [← he _ _ hk,show i-1+1 = i by omega]; exact (hT _ hi).2⟩
  · intro v hv k hk h0
    rw [← he _ _ hk] at h0 ⊢
    exact hw _ hv _ (Nat.succ_lt_succ hk) h0

theorem descend_prime (hp : p.Prime) (hm : Fintype.card X ≠ 0) (hn : 0 < N)
    (h : Test X (p*N)) : Test X N := by
  let a := N.factorization p
  let w := N / p^a
  have hw : ¬p ∣ w := Nat.not_dvd_ordCompl hp hn.ne'
  have hw' : 0 < w := Nat.ordCompl_pos _ hn.ne'
  have he : N = p^a*w := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have he' : p*N = p^(a+1)*w := by rw [pow_succ',mul_assoc,← he]
  intro A B _ _ hr
  have hc := (hp.coprime_iff_not_dvd.mpr hw).pow_left (a+1)
  let U (i : X) := (Nat.chineseRemainder hc (p*A i) (A i)).val
  let D (j : X) := (Nat.chineseRemainder hc (B j) (p*B j)).val
  have hu (i : X) : U i ≡ p*A i [MOD p^(a+1)] ∧ U i ≡ A i [MOD w] :=
    (Nat.chineseRemainder hc (p*A i) (A i)).property
  have hd (j : X) : D j ≡ B j [MOD p^(a+1)] ∧ D j ≡ p*B j [MOD w] :=
    (Nat.chineseRemainder hc (B j) (p*B j)).property
  have hz : IsPrimitiveRoot (standard (p*N)) (p*N) :=
    Complex.isPrimitiveRoot_exp _ (Nat.mul_pos hp.pos hn).ne'
  have hpow (i j : X) :
      (standard (p*N)^U i)^D j = (standard N^A i)^B j := by
    have ht : U i * D j ≡ p * (A i * B j) [MOD p*N] := by
      rw [he',← Nat.modEq_and_modEq_iff_modEq_mul hc]
      exact ⟨by rw [← mul_assoc]; exact (hu i).1.mul (hd j).1,
        by rw [mul_left_comm p]; exact (hu i).2.mul (hd j).2⟩
    have hs : standard (p*N)^p = standard N := by rw [mul_comm, standard_pow hn hp.pos]
    rw [← pow_mul,← pow_mul,← hs,← pow_mul, pow_eq_pow_mod (U i * D j) hz.pow_eq_one,
      pow_eq_pow_mod (p*(A i * B j)) hz.pow_eq_one]
    exact congrArg ((standard (p*N)) ^ ·) ht
  have hrow : rows (standard (p*N)) U D := by
    intro i j hij
    simp_rw [hpow]
    exact hr i j hij
  have hlt (i : X) : U i < p*N := by
    rw [he']
    exact Nat.chineseRemainder_lt_mul hc _ _ (pow_ne_zero _ hp.ne_zero) hw'.ne'
  have hcm := h.apply (Nat.mul_pos hp.pos hn) hlt hrow
  rw [he'] at hcm
  obtain ⟨ht,hs⟩ := (split hp hw (fun i => (hu i).2)
    (V:=residues hp.pos (a+1) (fun i => p*A i))
    (fun i => by simpa [Nat.ModEq,residues] using (hu i).1)).mp hcm
  rw [he]
  apply (split hp hw (fun i => Nat.ModEq.refl (A i))
    (V:=residues hp.pos a A) (fun i => by simp [Nat.ModEq,residues])).mpr
  exact ⟨ht,unshift hp hm hs⟩

theorem descend {M : ℕ} (hm : Fintype.card X ≠ 0) (hM : 0 < M)
    (hd : N ∣ M) (h : Test X M) : Test X N := by
  obtain ⟨u,rfl⟩ := hd
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases he : u = 1
    · simpa [he] using h
    obtain ⟨p,hp,v,rfl⟩ := Nat.exists_prime_and_dvd he
    rw [mul_left_comm] at hM h
    have hv := Nat.pos_of_mul_pos_left hM
    have hv' := Nat.pos_of_mul_pos_left hv
    exact ih v (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hv') hv
      (descend_prime hp hm hv h)

theorem one_test {b : ℕ → ℕ} (hm : Fintype.card X ≠ 0) (hc : Trial X b)
    (hs : ∀ p : ℕ, p.Prime → ¬p ∣ 2 * Fintype.card X → b p = 0) :
    (∀ N : ℕ, 0 < N → Test X N) ↔ Test X (conductor (Fintype.card X) b) := by
  exact ⟨fun h => h _ (conductor_pos ..),fun h => (finite_test hm hc hs).mpr
    (fun _ hd => descend hm (conductor_pos ..) hd h)⟩

#print axioms unshift
#print axioms descend
#print axioms one_test
end Fuglede.Global

import FugledeDigitsGrid

/-! Explicit product coordinates for a cyclic spectrum. No CRT choice,
integrality assumption, or matrix inverse is required as input. -/

noncomputable section
namespace Fuglede.Digits
open Matrix Fuglede.Blocks Fuglede.Cyclic

variable {X : Type*} [Fintype X] [DecidableEq X] {N p a w : ℕ} {A B : X → ℕ}

def standard (N : ℕ) := Complex.exp (2*Real.pi*Complex.I/(N:ℂ))

theorem standard_pow {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    standard (m*n)^n = standard m := by
  have hm' : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold standard
  rw [← Complex.exp_nat_mul,Nat.cast_mul]
  congr 1
  field_simp

theorem scaled_exists {m n : ℕ} (hm : 0 < m) (hc : m.Coprime n) (x : ℕ) :
    ∃ y : ℕ, x ≡ n*y [MOD m] := by
  let f : Fin m → Fin m := fun i => ⟨n*i.val % m, Nat.mod_lt _ hm⟩
  have hi : Function.Injective f := by
    intro i j he
    have h : n*i.val ≡ n*j.val [MOD m] := congrArg Fin.val he
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hc h).eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨i,he⟩ := Finite.surjective_of_injective hi ⟨x%m,Nat.mod_lt _ hm⟩
  exact ⟨i.val,congrArg Fin.val he.symm⟩

theorem cyclic_input (hp : p.Prime) (hn : 0 < N) (he : N = p^a*w) (hw : ¬ p ∣ w)
    (hr : rows (standard N) A B) (hm : Fintype.card X ≠ 0) :
    IsPrimitiveRoot (standard N) N ∧ (standard N)^w = root p a ∧
      ∃ (y b : X → ℕ) (A0 : Matrix X X ℂ), (∀ z, B z ≡ w*y z [MOD p^a]) ∧
        (∀ z, B z ≡ p^a*b z [MOD w]) ∧
        (∀ i j, A0 i j = (standard w)^(A i * b j)) ∧ Flat A0 ∧
        (∀ i j, IsIntegral ℤ (A0 i j)) ∧ kernel p a A0 A y = fourier (standard N) A B ∧
        Orth (kernel p a A0 A y) := by
  have hz : IsPrimitiveRoot (standard N) N := Complex.isPrimitiveRoot_exp _ hn.ne'
  have hw' : 0 < w := Nat.pos_of_ne_zero (fun h => hw (h.symm ▸ dvd_zero _))
  have hp' : 0 < p^a := pow_pos hp.pos _
  have hroot : (standard N)^w = root p a := by
    rw [he, standard_pow hp' hw']
    rfl
  have hroot' : (standard N)^(p^a) = standard w := by
    rw [he,Nat.mul_comm,standard_pow hw' hp']
  have hζ : IsPrimitiveRoot (standard w) w := Complex.isPrimitiveRoot_exp _ hw'.ne'
  have hc := (hp.coprime_iff_not_dvd.mpr hw).pow_left a
  choose y hy using fun z => scaled_exists hp' hc (B z)
  choose b hb using fun z => scaled_exists hw' hc.symm (B z)
  let A0 := Matrix.of fun i j => (standard w)^(A i * b j)
  have hκ : kernel p a A0 A y = fourier (standard N) A B := by
    ext i j
    have hcon : p^a*b j + w*y j ≡ B j [MOD N] := by
      rw [he, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
      constructor
      · simpa only [Nat.ModEq,Nat.mul_add_mod_self_left] using (hy j).symm
      · simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using (hb j).symm
    simp only [kernel, A0, Matrix.of_apply, fourier, ← hroot, ← hroot',
      ← pow_mul, ← pow_add]
    rw [show p^a * (A i * b j) + w * (A i * y j) = A i * (p^a*b j + w*y j) by ring,
      pow_eq_pow_mod _ hz.pow_eq_one, pow_eq_pow_mod (A i * B j) hz.pow_eq_one]
    exact congrArg ((standard N) ^ ·) (hcon.mul_left (A i))
  refine ⟨hz,hroot,y,b,A0,hy,hb,fun _ _ => rfl,?_,?_,hκ,?_⟩
  · exact fun _ _ => phase_root hw' hζ _
  · exact fun _ _ => (hζ.isIntegral hw').pow _
  · have hi := mul_eq_one_comm.mp (inverses hn hz hr (Equiv.refl X) hm)
    rw [back_star hn hz,Matrix.star_eq_conjTranspose,Matrix.mul_smul] at hi
    unfold Orth
    rw [hκ,← hi,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm)]

#print axioms cyclic_input
end Fuglede.Digits


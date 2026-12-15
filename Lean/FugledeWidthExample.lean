import FugledeWidthChain

/-! Two-sided branching can last longer than the total number of prime
factors of the list cardinality. Even both canonical sides may be flat. -/
open Finset Fuglede.Cyclic
namespace Fuglede.Width.Example

variable {t D : ℕ} {ζ : ℂ}

def shear (D : ℕ) (d : Fin t → ℕ) (x : Fin t × Fin t) : ℕ :=
  d x.1 + D*t*x.2.val

private theorem harmonic {ξ : ℂ} (hz : IsPrimitiveRoot ξ t)
    (i k : Fin t) (hik : i ≠ k) :
    ∑ j : Fin t, (ξ^i.val / ξ^k.val)^j.val = 0 := by
  have ht := Nat.zero_lt_of_lt i.isLt
  have hne : ξ^i.val / ξ^k.val ≠ 1 := fun h =>
    hik (Fin.ext (hz.pow_inj i.isLt k.isLt ((div_eq_one_iff_eq
      (pow_ne_zero _ (hz.ne_zero ht.ne'))).mp h)))
  have he (x : ℕ) : (ξ^x)^t = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  rw [Fin.sum_univ_eq_sum_range (fun j => (ξ^i.val / ξ^k.val)^j),
    geom_sum_eq hne, div_pow,he,he,div_one,sub_self,zero_div]

/-- Diagonal CRT lifts of a full t-by-t grid, with arbitrary low coordinate
representatives. The argument is valid even when t is composite. -/
theorem shear_rows (hn : 0 < D*t*t) (hz : IsPrimitiveRoot ζ (D*t*t))
    (d : Fin t → ℕ) (hd : ∀ i, d i % t = i.val) :
    rows ζ (shear D d) (shear D d) := by
  let ξ := ζ^(D*t)
  have hx : IsPrimitiveRoot ξ t := hz.pow hn rfl
  have hnz := hz.ne_zero hn.ne'
  have hred (i : Fin t) : ξ^(d i) = ξ^i.val := by
    rw [pow_eq_pow_mod _ hx.pow_eq_one,hd]
  have hpow (i j : Fin t) : (ζ^(shear D d (i,j)))^(D*t) = ξ^i.val := by
    rw [← pow_mul,mul_comm,pow_mul]
    change ξ^(d i + D*t*j.val) = _
    rw [pow_add,hred,pow_mul,mul_comm D t,pow_mul,hx.pow_eq_one,one_pow,one_pow,mul_one]
  rintro ⟨i,j⟩ ⟨k,l⟩ hne
  rw [Fintype.sum_prod_type]
  by_cases h : i = k
  · subst k
    have hj : j ≠ l := fun he => hne (by rw [he])
    have hh (u v : Fin t) :
        (ζ^shear D d (i,j))^shear D d (u,v) / (ζ^shear D d (i,l))^shear D d (u,v) =
          (ξ^j.val/ξ^l.val)^u.val := by
      have hpow' (c : Fin t) : (ζ^shear D d (i,c))^shear D d (u,v) =
          (ζ^shear D d (u,v))^(d i) * (ξ^c.val)^u.val := by
        rw [← pow_mul,mul_comm,pow_mul]
        change _^(d i + D*t*c.val) = _
        rw [pow_add,pow_mul _ (D*t),hpow,← pow_mul ξ u.val,← pow_mul ξ c.val,mul_comm u.val]
      rw [hpow',hpow',mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ hnz)),div_pow]
    simp_rw [hh,sum_const,card_univ,Fintype.card_fin]
    rw [← smul_sum,harmonic hx j l hj,smul_zero]
  · apply sum_eq_zero
    intro u _
    have hh (v : Fin t) :
        (ζ^shear D d (i,j))^shear D d (u,v) / (ζ^shear D d (k,l))^shear D d (u,v) =
        ((ζ^shear D d (i,j))^(d u) / (ζ^shear D d (k,l))^(d u)) *
          (ξ^i.val/ξ^k.val)^v.val := by
      change _^(d u + D*t*v.val) / _^(d u + D*t*v.val) = _
      rw [pow_add,pow_add,pow_mul _ (D*t),pow_mul _ (D*t),hpow,hpow,div_pow,div_mul_div_comm]
    simp_rw [hh]
    rw [← mul_sum,harmonic hx i k h,mul_zero]

#print axioms shear_rows




def base (i : Fin 5) : ℕ := if i = 3 then 8 else i.val
def A : Fin 5 × Fin 5 → ℕ := shear 8 base

theorem bounded (i : Fin 5 × Fin 5) : A i < 200 := by
  unfold A shear base
  split <;> omega

theorem spectral {z : ℂ} (hz : IsPrimitiveRoot z 200) : rows z A A := by
  apply shear_rows (D:=8) (by decide) hz
  exact (by decide : ∀ i : Fin 5, base i % 5 = i.val)

theorem split_all : Fuglede.Binary.both 2 3 A A = range 3 := by
  have hs (k : ℕ) (hk : k < 3) :
      Height.width A 2 k < Height.width A 2 (k+1) := by
    have he : ∃ i : Fin 5 × Fin 5,
        A (0,0) % 2^k = A i % 2^k ∧ A (0,0) % 2^(k+1) ≠ A i % 2^(k+1) := by
      interval_cases k
      · exact ⟨(1,0),by decide⟩
      · exact ⟨(2,0),by decide⟩
      · exact ⟨(4,0),by decide⟩
    obtain ⟨i,h,h'⟩ := he
    exact Fuglede.Binary.increase h h'
  ext k
  rw [Fuglede.Binary.both,mem_filter,mem_range]
  exact ⟨fun h => h.1,fun h => ⟨h,hs k h,hs _ (by omega)⟩⟩

theorem fibre_formula (k : ℕ) (hk : k ≤ 3) (u : ℕ) :
    (fibre A (2^k) u).card = (fibre base (2^k) u).card * 5 := by
  have hd : 2^k ∣ 8*5 := dvd_trans (Nat.pow_dvd_pow 2 hk) (by decide)
  have he (i : Fin 5 × Fin 5) : A i % 2^k = base i.1 % 2^k := by
    exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd i.2.val))
  have hf : fibre A (2^k) u = (fibre base (2^k) u) ×ˢ (univ : Finset (Fin 5)) := by
    ext
    simp only [fibre, mem_filter,mem_univ,mem_product,he,and_true]
  rw [hf,card_product,card_univ,Fintype.card_fin]

theorem flat (k : ℕ) (h : 1 ≤ k) (hk : k ≤ 3) : mass A 2 k = 5 := by
  apply Nat.dvd_antisymm
  · have he : (fibre base (2^k) 1).card = 1 := by interval_cases k <;> decide
    have hd := mass_dvd A 2 k 1
    rw [fibre_formula k hk,he,one_mul] at hd
    exact hd
  · apply Finset.dvd_gcd
    intro i _
    rw [fibre_formula k hk]
    exact dvd_mul_left ..

theorem failure :
    (Fuglede.Binary.both 2 3 A A).card > (Fintype.card (Fin 5 × Fin 5)).primeFactorsList.length ∧
    ∀ k, 1 ≤ k → k ≤ 3 → side A 2 k = 5 := by
  rw [split_all,card_range,Fintype.card_prod,Fintype.card_fin]
  constructor
  · rw [← pow_two,(by decide : Nat.Prime 5).primeFactorsList_pow, List.length_replicate]
    decide
  intro k h hk
  rw [side,flat k h hk,Fintype.card_prod,Fintype.card_fin]

#print axioms spectral
#print axioms split_all
#print axioms failure
end Fuglede.Width.Example



import FugledeThreeTranslates

/-! A pair of orthogonal rows which cannot extend to a full spectrum. -/

open Finset Fuglede.Cyclic
namespace Fuglede.Three.Example

def centres (i : Fin 11) : ℕ :=
  1728*i.val + if i.val < 8 then 1188*(i.val % 2) else 1584*(i.val-8)

theorem centres_residue (i : Fin 11) : centres i % 11 = i.val := by
  unfold centres
  split <;> omega

def columns := layerList 35937 10648 4 9 centres

theorem centre_sum {w : ℂ} (hw : IsPrimitiveRoot w 216) :
    ∑ i, w^(centres i) = 0 := by
  have h₂ : w^108 ≠ 1 := by
    intro h
    exact (IsPrimitiveRoot.iff (by decide : 0 < 216) |>.mp hw).2 108 (by decide) (by decide) h
  have h₃ : w^72 ≠ 1 := by
    intro h
    exact (IsPrimitiveRoot.iff (by decide : 0 < 216) |>.mp hw).2 72 (by decide) (by decide) h
  have h₁ : 1 + w^108 = 0 := by
    have h := geom_sum_eq h₂ 2
    rw [←pow_mul,show 108*2=216 by decide,hw.pow_eq_one] at h
    simpa [sum_range_succ] using h
  have h₀ : 1 + w^72 + w^144 = 0 := by
    have h := geom_sum_eq h₃ 3
    rw [←pow_mul,show 72*3=216 by decide,hw.pow_eq_one] at h
    simpa [sum_range_succ,← pow_mul] using h
  have he (i : Fin 11) : w^(centres i) = w^(centres i % 216) :=
    pow_eq_pow_mod _ hw.pow_eq_one
  simp_rw [he]
  rw [show (∑ i, w^(centres i % 216)) =
      1+w^108+1+w^108+1+w^108+1+w^108+1+w^72+w^144 from by
        simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
        norm_num [centres]
        ring]
  linear_combination 4*h₁+h₀

theorem vanishing {w : ℂ} (hw : IsPrimitiveRoot w 216) :
    ∑ b, w^(columns b) = 0 := by
  unfold columns
  rw [layer_factor,centre_sum hw,mul_zero,mul_zero]

/-- The row gap is 238249, a multiple of 1331 congruent to 1 modulo 216. -/
theorem orthogonal {ξ : ℂ} (hz : IsPrimitiveRoot ξ 287496) :
    ZeroPair ξ columns 238249 0 ∧ ZeroPair ξ columns 0 238249 := by
  have hi : IsPrimitiveRoot (ξ^1331) 216 := hz.pow (by decide) (by decide)
  have h₁ : IsPrimitiveRoot (ξ^238249) 216 := by
    rw [show 238249=1331*179 by decide,pow_mul]
    exact hi.pow_of_coprime 179 (by decide)
  have h₂ : IsPrimitiveRoot (ξ^49247) 216 := by
    rw [show 49247=1331*37 by decide,pow_mul]
    exact hi.pow_of_coprime 37 (by decide)
  have he : (ξ^238249)⁻¹ = ξ^49247 := by
    apply inv_eq_of_mul_eq_one_right
    rw [←pow_add,show 238249+49247=287496 by decide,hz.pow_eq_one]
  constructor
  · simpa only [ZeroPair,pow_zero,one_pow,div_one] using vanishing h₁
  · simp only [ZeroPair,pow_zero,one_pow,one_div,← inv_pow,he]
    exact vanishing h₂

#print axioms orthogonal



def top := words 1 1 2 2 2 (by decide : Nat.Prime 2) (by decide : Nat.Prime 3)
  (by decide : Nat.Prime 11) (N := 287496)

theorem gap_box : top 238249 = top 0 := by decide

theorem example_tiles {ξ : ℂ} (hz : IsPrimitiveRoot ξ 287496)
    {X : Type*} [Fintype X] (A : X → ℕ)
    (hA : ∀ i, A i < 287496) (hm : Fintype.card X = 396) (hs : rows ξ A columns) :
    Function.Bijective (fun z : X × {u : ZMod 287496 // top u = top 0} =>
      (A z.1 : ZMod 287496) + z.2.1) :=
  translated_layers (h := 1) (k := 1) (l := 2) (t := 2) (c := 2)
    (D := 35937) (E := 10648) (by decide : Nat.Prime 2) (by decide : Nat.Prime 3)
    (by decide : Nat.Prime 11) (by decide) (by decide) (by decide) (by decide)
    hz (by decide) (by decide) centres centres_residue A hA hm hs

/-- The displayed orthogonal pair cannot occur in a full spectrum. -/
theorem no_extension {ξ : ℂ} (hz : IsPrimitiveRoot ξ 287496)
    {X : Type*} [Fintype X] (A : X → ℕ)
    (hA : ∀ i, A i < 287496) (hm : Fintype.card X = 396)
    {i j : X} (hi : A i = 0) (hj : A j = 238249) : ¬ rows ξ A columns := by
  intro hs
  have hu := (example_tiles hz A hA hm hs).1
  let u : {u : ZMod 287496 // top u = top 0} := ⟨238249,gap_box⟩
  let v : {u : ZMod 287496 // top u = top 0} := ⟨0,rfl⟩
  have he : (i,u) = (j,v) := by
    apply hu
    simp [u,v,hi,hj]
  have hh := (Prod.mk.inj he).1
  exact (by rw [hh,hj] at hi; omega : False)

#print axioms no_extension
end Fuglede.Three.Example

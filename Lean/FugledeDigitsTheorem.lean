import FugledeDigitsSelection

/-!
Simultaneous deletion, joint valuation, and conditional lifting.
The determinant shape is an explicit hypothesis.
-/

noncomputable section
namespace Fuglede.Digits
open Matrix Finset
open scoped ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I] {p a : ℕ}

def Orth (U : Matrix I I ℂ) : Prop := U * Uᴴ = (Fintype.card I:ℂ) • (1 : Matrix I I ℂ)

theorem Orth.det_ne_zero {U : Matrix I I ℂ} (hm : Fintype.card I ≠ 0) (hu : Orth U) :
    U.det ≠ 0 := by
  intro hz
  have hdet := norm_det U _ rfl hu
  rw [hz, zero_mul] at hdet
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hm) hdet.symm

def shorter (p a : ℕ) (A : Matrix I I ℂ) (x y : I → ℕ) (ks : List ℕ) (f : ℕ → ℕ → ℕ) :=
  kernel p ks.length A (fun i => pack p (updated p (x i) f) ks)
    (fun j => rpack p (other p a (y j)) ks)

variable {hp : 0 < p} {A : Matrix I I ℂ} {x y : I → ℕ}
  {c : ℂ} {d : Parent p a → ℕ} {r : Parent p a → Fin p → Fin p → ℕ}

/-- A simultaneous if-and-only-if, including all prefix translations. -/
theorem simultaneous (hbig : 1 < p) (hm : Fintype.card I ≠ 0)
    (ha : Flat A) (hu : Orth (kernel p a A x y)) (hs : Shape (paths hp a A x y) c d r)
    (ks : List ℕ) (hsub : ∀ k ∈ ks, k < a) (hord : ks.Pairwise (· < ·))
    (f : ℕ → ℕ → ℕ) :
    (Orth (shorter p a A x y ks f) ↔ ∀ g, g.1.val ∉ ks → d g = 0) ∧
    ((shorter p a A x y ks f).det ≠ 0 ↔ ∀ g, g.1.val ∉ ks → d g = 0) := by
  rw [← full_character hp a A x y] at hu
  have h := hs.deletion_iff (selected p a (fun _ _ => 0) (List.range a))
    (selected p a f ks) (fun g => g.1.val ∉ ks) hm ha
    (selected_flat hp _ _) (selected_flat hp _ _) hu
    (fun g => selected_keep hp _ _ g (List.mem_range.mpr g.1.isLt))
    (fun g h => selected_keep hp _ _ g (not_not.mp h))
    (fun g => selected_singular hbig _ _ g)
  rw [recovered hp a A x y f ks hsub hord] at h
  exact h

/-- Total valuation from determinant shape for these very same paths. -/
theorem total_bound (hprime : p.Prime) (hm : Fintype.card I ≠ 0)
    (ha : Flat A) (hint : ∀ i j, IsIntegral ℤ (A i j))
    (hu : Orth (kernel p a A x y)) (hs : Shape (paths hp a A x y) c d r) :
    IsIntegral ℤ c ∧ p^(p*∑ g, d g) ∣ (Fintype.card I)^(Fintype.card I) ∧
    p*(∑ g, d g) ≤ (Fintype.card I)*(Fintype.card I).factorization p := by
  let H := localMask p 0 0 0
  have hH := local_unitary hp 0 0 0
  rw [← full_character hp a A x y] at hu
  have hU := hs.replace _ (fun _ => H) hm ha (selected_flat hp _ _) (fun _ => local_flat hp _ _ _)
    hu (by
      intro g _
      rw [norm_det H _ rfl hH, norm_det _ _ rfl
        (selected_keep hp _ _ g (List.mem_range.mpr g.1.isLt))])
  rw [Fintype.card_fin] at hH
  exact hs.valuation H _ _ hprime hm rfl (Fintype.card_fin _) hint hU hH (local_flat hp _ _ _)

/-- From the shape, the local trace identities and crossed ranks, the
small-size case reduces to a single level or no level, uniformly for all
prefix shifts. -/
theorem small_size (hprime : p.Prime) (hm : Fintype.card I ≠ 0)
    (hsmall : Fintype.card I < p^2)
    (ha : Flat A) (hint : ∀ i j, IsIntegral ℤ (A i j))
    (hu : Orth (kernel p a A x y)) (hs : Shape (paths hp a A x y) c d r)
    (s t u : Parent p a → ℕ)
    (hloc : ∀ g, p * (s g * t g) = Fintype.card I * (p * u g + d g))
    (hcross : ∀ g h, g.1.val < h.1.val → Fintype.card I ∣ s g * t h) :
    ∃ ks : List ℕ, ks.length ≤ 1 ∧ (∀ k ∈ ks, k < a) ∧ ks.Pairwise (· < ·) ∧
      (∀ g, g.1.val ∉ ks → d g = 0) ∧ ∀ f, Orth (shorter p a A x y ks f) := by
  have hb := (total_bound hprime hm ha hint hu hs).2.2
  have hD (g : Parent p a) : p * d g ≤ Fintype.card I * (Fintype.card I).factorization p :=
    (Nat.mul_le_mul_left p (single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (mem_univ g))).trans hb
  have chooseList : ∃ ks : List ℕ, ks.length ≤ 1 ∧ (∀ k ∈ ks, k < a) ∧
      ks.Pairwise (· < ·) ∧ (∀ g, g.1.val ∉ ks → d g = 0) := by
    by_cases h : ∃ g, 0 < d g
    · obtain ⟨g,hg⟩ := h
      have hpm : p ∣ Fintype.card I := by
        by_contra hn
        have he := hD g
        rw [Nat.factorization_eq_zero_of_not_dvd hn, mul_zero] at he
        exact (not_le.mpr (Nat.mul_pos hp hg)) he
      have hv : (Fintype.card I).factorization p ≤ 1 := by
        by_contra! he
        exact (not_le.mpr hsmall) (Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
          ((hprime.pow_dvd_iff_le_factorization hm).mpr he))
      have hr (l : Parent p a) : p * d l ≤ Fintype.card I :=
        (hD l).trans (by simpa using Nat.mul_le_mul_left (Fintype.card I) hv)
      have ho := one_active_level hprime (Nat.pos_of_ne_zero hm) hsmall hpm
        (fun l : Parent p a => l.1.val) s t d u hloc hr hcross
      refine ⟨[g.1.val], by simp, by simp, by simp, ?_⟩
      intro l hl
      exact Nat.eq_zero_of_not_pos (fun hpos => hl (List.mem_singleton.mpr (ho l g hpos hg)))
    · push Not at h
      exact ⟨[], by simp, by simp, by simp, fun g _ => Nat.eq_zero_of_le_zero (h g)⟩
  obtain ⟨ks,hks,hsub,hord,hd⟩ := chooseList
  exact ⟨ks,hks,hsub,hord,hd,fun f =>
    (simultaneous hprime.one_lt hm ha hu hs ks hsub hord f).1.mpr hd⟩

#print axioms simultaneous
#print axioms total_bound
#print axioms small_size
section Lift
variable {K : Type*}

def transverse (ν : K → K → ℂ) (X Y : I → ZMod (p^a) × K) : Matrix I I ℂ :=
  Matrix.of fun i j => ν (X i).2 (Y j).2

def coord (X : I → ZMod (p^a) × K) (i : I) := (X i).1.val

/-- ν can be any pairing on the transverse group. The unnormalised
character matrix is used throughout. -/
def Spectral (p a : ℕ) (ν : K → K → ℂ) (X Y : I → ZMod (p^a) × K) : Prop :=
  Orth (kernel p a (transverse ν X Y) (coord X) (coord Y))

def dual (p a : ℕ) (ks : List ℕ) (z : ZMod (p^a) × K) : ZMod (p^ks.length) × K :=
  (↑(rpack p (other p a z.1.val) ks), z.2)

theorem Spectral.injective {ν : K → K → ℂ} {X Y : I → ZMod (p^a) × K}
    (h : Spectral p a ν X Y) (hm : Fintype.card I ≠ 0) :
    Function.Injective X ∧ Function.Injective Y := by
  have hn := Orth.det_ne_zero hm h
  constructor
  · intro i j hij
    by_contra he
    apply hn
    apply Matrix.det_zero_of_row_eq he
    funext k
    simp only [kernel,Matrix.of_apply,transverse,coord,hij]
  · intro i j hij
    by_contra he
    apply hn
    apply Matrix.det_zero_of_column_eq he
    intro k
    simp only [kernel,Matrix.of_apply,transverse,coord,hij]

variable {ν : K → K → ℂ} {X Y : I → ZMod (p^a) × K}

/-- All translated compressions have one and the same explicit spectrum.
Their labels are therefore injective. -/
theorem common_spectrum (hbig : 1 < p) (hm : Fintype.card I ≠ 0)
    (ha : Flat (transverse ν X Y)) (hu : Spectral p a ν X Y)
    (hs : Shape (paths hp a (transverse ν X Y) (coord X) (coord Y)) c d r)
    (ks : List ℕ) (hsub : ∀ k ∈ ks, k < a) (hord : ks.Pairwise (· < ·))
    (hd : ∀ g, g.1.val ∉ ks → d g = 0) (f : ℕ → ℕ → ℕ) :
    Spectral p ks.length ν (shifted p a ks f ∘ X) (dual p a ks ∘ Y) := by
  have h := (simultaneous hbig hm ha hu hs ks hsub hord f).1.mpr hd
  unfold Spectral
  have he : kernel p ks.length
      (transverse ν (shifted p a ks f ∘ X) (dual p a ks ∘ Y))
      (coord (shifted p a ks f ∘ X)) (coord (dual p a ks ∘ Y)) =
      shorter p a (transverse ν X Y) (coord X) (coord Y) ks f := by
    ext i j
    simp only [shorter,kernel,transverse,coord,Matrix.of_apply, Function.comp_apply,
      shifted,dual,ZMod.val_natCast]
    congr 1
    have hz := (root_primitive hp ks.length).pow_eq_one
    rw [pow_eq_pow_mod _ hz, ← Nat.mul_mod, ← pow_eq_pow_mod _ hz]
    rfl
  rw [he]
  exact h

variable [AddCommGroup K]

/-- A concrete conditional lift. No homomorphism, constant-fibre or
injectivity assumption is made on the digit projection. -/
theorem lift_chain [NeZero (p^a)] (hbig : 1 < p) (hm : Fintype.card I ≠ 0)
    (ha : Flat (transverse ν X Y)) (hu : Spectral p a ν X Y)
    (hs : Shape (paths hp a (transverse ν X Y) (coord X) (coord Y)) c d r)
    (ks : List ℕ) (hsub : ∀ k ∈ ks, k < a) (hord : ks.Pairwise (· < ·))
    (hd : ∀ g, g.1.val ∉ ks → d g = 0)
    (C : Set (ZMod (p^ks.length) × K))
    (hc : ∀ V, Spectral p ks.length ν V (dual p a ks ∘ Y) → Tiles V C) :
    Tiles X (liftComplement (compress p a ks) C) := by
  apply lift_digits hp ks hsub X C
  intro f
  exact hc _ (common_spectrum hbig hm ha hu hs ks hsub hord hd f)

#print axioms common_spectrum
#print axioms Spectral.injective
#print axioms lift_chain
end Lift
end Fuglede.Digits


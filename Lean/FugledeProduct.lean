import FugledeCover

/-! One fixed compression tests all cyclic factors of a product
complement. No hypothesis on the group of transverse translations
other than commutativity, and no assumption of spectrality. -/

noncomputable section
open Finset
namespace Fuglede.Cover
open Digits Switch
variable {I G : Type*} [Fintype I] [AddCommGroup G]
variable {p a n : ℕ} {L : ℕ → ℕ}

def slice (Y : I → G) (D : Set G) (t : G) : Finset I := by
  classical
  exact univ.filter fun i => t - Y i ∈ D

theorem mem_slice (Y : I → G) (D : Set G) (t : G) (i : I) :
    i ∈ slice Y D t ↔ t - Y i ∈ D := by
  classical
  simp [slice]

theorem product_iff {b : ℕ} [NeZero b] (Y : I → G) (D : Set G) (x : I → ℕ)
    (C : Set (ZMod b)) :
    Tiles (fun i => ((x i : ZMod b), Y i)) (C ×ˢ D) ↔
    Shared b (Set.range (slice Y D)) x (fun c : C => c.val.val) := by
  classical
  have hs (T : Finset I) :
      Function.Bijective (fun z : T × C => ((x z.1.val + z.2.val.val : ℕ) : ZMod b)) ↔
      Tiles (fun i : T => (x i.val : ZMod b)) C := by
    rw [tiles_iff_bijective]
    simp only [Nat.cast_add,ZMod.natCast_zmod_val]
  constructor
  · intro h T ht
    obtain ⟨t,rfl⟩ := ht
    apply (hs _).mpr
    intro z
    obtain ⟨i,hi,huniq⟩ := h (z,t)
    change z - (x i : ZMod b) ∈ C ∧ t - Y i ∈ D at hi
    refine ⟨⟨i,(mem_slice Y D t _).mpr hi.2⟩,hi.1,?_⟩
    intro j hj
    exact Subtype.ext (huniq j.val ⟨hj,(mem_slice Y D t _).mp j.property⟩)
  · rintro h ⟨z,t⟩
    obtain ⟨i,hi,huniq⟩ := (hs (slice Y D t)).mp (h _ ⟨t,rfl⟩) z
    refine ⟨i.val,⟨hi,(mem_slice Y D t _).mp i.property⟩,?_⟩
    intro j hj
    exact congrArg Subtype.val (huniq ⟨j,(mem_slice Y D t _).mpr hj.2⟩ hj.1)

def project (p a n : ℕ) (L : ℕ → ℕ) (z : ZMod (p^a) × G) : ZMod (p^n) × G :=
  (↑(pack p (fun k => digit p k z.1.val) (positions L n)),z.2)

def label [NeZero (p^a)] (X : I → ZMod (p^a) × G) (i : I) : Fin (p^a) :=
  ⟨(X i).1.val,(X i).1.val_lt⟩

def chosen [NeZero (p^a)] (L : ℕ → ℕ) (n : ℕ) (X : I → ZMod (p^a) × G)
    (f : Choice (Fin (p^a))) (i : I) : ZMod (p^n) × G :=
  (↑(packed p L f n (label X i)),(X i).2)

/-- For fixed transverse factor D the choice is made BEFORE the cyclic
factor C. A single tiling lifts. It need not be the unshifted one. -/
theorem product_lift (hp : p.Prime) [NeZero (p^a)] [NeZero (p^n)]
    (hL : StrictMono L) (hsub : ∀ k < n, L k < a)
    (X : I → ZMod (p^a) × G) (D : Set G) :
    ∃ f, ∀ C : Set (ZMod (p^n)),
      Tiles (chosen L n X f) (C ×ˢ D) →
      Tiles X (liftComplement (project p a n L) (C ×ˢ D)) := by
  classical
  let Y (i : I) := (X i).2
  let S := Set.range (slice Y D)
  obtain ⟨f,hf⟩ := common_witness (n:=n) hp hL (label X) S
  refine ⟨f,?_⟩
  intro C ht
  have hc := (product_iff Y D (fun i => packed p L f n (label X i)) C).mp ht
  apply (lift_iff _ _ _).mpr
  intro t
  let g (k u : ℕ) := (u + (-t.1).val) / p^k
  have he (i : I) : -project p a n L (X i - t) =
      ((0,t.2) : ZMod (p^n) × G) - ((code p L g n (label X i) : ZMod (p^n)),Y i) := by
    apply Prod.ext
    · simp only [project, Prod.fst_neg, Prod.fst_sub, zero_sub]
      rw [sub_eq_add_neg]
      congr 2
      apply pack_congr
      intro k hk
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
      exact digit_add hp.pos _ (hsub j (List.mem_range.mp hj)) (X i).1 (-t.1)
    · simp [project,Y]
  simp_rw [he]
  have hu := hf C (fun c : C => c.val.val) hc g
  exact (product_iff Y D (fun i => code p L g n (label X i)) C).mpr hu (0,t.2)

#print axioms product_iff
#print axioms product_lift
end Fuglede.Cover

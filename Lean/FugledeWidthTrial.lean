import FugledeWidth
import FugledeWidthEnumerate
import FugledeBlocksHeight
import FugledeDigitsEnd
import FugledeBinary

/-!
# Finite-depth spectral tests for every prime

The regular branch keeps only coupled levels of the exact determinant.
At two the retained levels are the shared branching positions.
The two tests may use different translated digit lists.
-/

noncomputable section
namespace Fuglede.Width
open Matrix Finset Fuglede.Cyclic Fuglede.Blocks Fuglede.Switch Fuglede.Digits

variable {X : Type*} [Fintype X] [DecidableEq X]
  {p a N w n : ℕ} {A B : X → ℕ} {L : ℕ → ℕ}

def treeCap (p m : ℕ) := 1 + 2 * ((shortSide m-1)/(p-1))

def massCap (p m : ℕ) := (m * m.factorization p + p*(p-1)*m.factorization p) / p^2

def cap (p m : ℕ) := if 2 < p then min (treeCap p m) (massCap p m) else treeCap p m

theorem cap_le (p m : ℕ) : cap p m ≤ treeCap p m := by
  unfold cap
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem active_count (hp : p.Prime) (hn : 0 < N) (he : N = p^a*w) (hw : ¬ p ∣ w)
    (hA : ∀ i, A i < N) (hr : rows (standard N) A B) (hm : Fintype.card X ≠ 0)
    (R : Reduction hp.pos a N w A B) : R.activeLevels.card ≤ cap p (Fintype.card X) := by
  have hz : IsPrimitiveRoot (standard N) N := Complex.isPrimitiveRoot_exp _ hn.ne'
  have hs : R.activeLevels ⊆ range a := by
    intro k hk
    obtain ⟨g,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr g.1.isLt
  have hv : R.activeLevels.card ≤ treeCap p (Fintype.card X) :=
    full_count hp hn hz (he ▸ dvd_mul_right _ _) hA hr (Equiv.refl X) hm
      R.activeLevels hs (fun k hk => (R.widths hp hw hm k hk).1)
        (fun k hk => (R.widths hp hw hm k hk).2)
  rw [cap]
  split
  · apply le_min hv
    rw [massCap, Nat.le_div_iff_mul_le (pow_pos hp.pos _), mul_comm]
    exact R.budget hp hm
  · exact hv

/-- Uniform for all primes. The depth bound uses only p and the size
of the spectral pair, independently of the exponent a. -/
theorem bounded (hp : p.Prime) (hn : 0 < N) (he : N = p^a*w) (hw : ¬ p ∣ w)
    (hA : ∀ i, A i < N) (hr : rows (standard N) A B) (hm : Fintype.card X ≠ 0) :
    ∃ (y b : X → ℕ) (A0 : Matrix X X ℂ) (S : Finset ℕ),
      (∀ j, B j ≡ w*y j [MOD p^a]) ∧ (∀ j, B j ≡ p^a*b j [MOD w]) ∧
      (∀ i j, A0 i j = (standard w)^(A i * b j)) ∧
      S ⊆ range a ∧ S.card ≤ cap p (Fintype.card X) ∧
      ∀ ks : List ℕ, (∀ k ∈ ks, k < a) → ks.Pairwise (· < ·) →
        (∀ k ∈ S, k ∈ ks) → ∀ f, Orth (shorter p a A0 A y ks f) := by
  by_cases hbig : 2 < p
  · obtain ⟨R⟩ := cyclic_reduction hp hbig hn he hw hA hr hm
    refine ⟨R.y,R.b,R.A0,R.activeLevels,R.scaled,R.trans,R.transverse,?_,
      active_count hp hn he hw hA hr hm R,?_⟩
    · intro k hk
      obtain ⟨g,_,rfl⟩ := mem_image.mp hk
      exact mem_range.mpr g.1.isLt
    · intro ks hks hord hkeep f
      apply (R.deletion ks hks hord f).1.mpr
      intro g h
      exact Nat.eq_zero_of_not_pos (fun hpos =>
        h (hkeep _ (mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,hpos⟩,rfl⟩)))
  · obtain ⟨y,b,A0,hy,hb,ht,hs⟩ := Fuglede.Binary.reduction hp hn he hw hA hr hm
    refine ⟨y,b,A0,Fuglede.Binary.both p a A B,hy,hb,ht,filter_subset ..,?_,hs⟩
    have hz : IsPrimitiveRoot (standard N) N := Complex.isPrimitiveRoot_exp _ hn.ne'
    have hp1 : p - 1 = 1 := by have := hp.two_le; omega
    rw [cap, if_neg hbig, treeCap, hp1, Nat.div_one]
    exact Fuglede.Binary.both_card hp hn hz (he ▸ dvd_mul_right _ _) hA hr hm
      (gap hm) (short_pos hm)

def test (p a : ℕ) (A0 : Matrix X X ℂ) (y : X → ℕ) (L : ℕ → ℕ) (n : ℕ)
    (V : X → Fin (p^n)) : Matrix X X ℂ :=
  kernel p n A0 (Fin.val ∘ V) (fun j => rpack p (other p a (y j)) (positions L n))

theorem trials (hp : p.Prime) (hn : 0 < N) (he : N = p^a*w) (hw : ¬ p ∣ w)
    (hA : ∀ i, A i < N) (hr : rows (standard N) A B) (hm : Fintype.card X ≠ 0) :
    ∃ (y b : X → ℕ) (A0 : Matrix X X ℂ) (L : ℕ → ℕ) (n : ℕ),
      (∀ j, B j ≡ w*y j [MOD p^a]) ∧ (∀ j, B j ≡ p^a*b j [MOD w]) ∧
      (∀ i j, A0 i j = (standard w)^(A i * b j)) ∧
      n ≤ cap p (Fintype.card X) ∧ StrictMono L ∧ (∀ k < n, L k < a) ∧
      (∀ W : Set (X → ℂ), ∃ V : X → Fin (p^n), Orth (test p a A0 y L n V) ∧
        (RowsCM p n V W → RowsCM p a (residues hp.pos a A) W)) ∧
      ∀ D : Set (ZMod w), ∃ V : X → Fin (p^n), Orth (test p a A0 y L n V) ∧
        ∀ C : Set (ZMod (p^n)),
          Tiles (fun i => ((↑(V i).val : ZMod (p^n)), (↑(A i) : ZMod w))) (C ×ˢ D) →
          ∃ T : Set (ZMod N), Tiles (fun i => (A i : ZMod N)) T := by
  obtain ⟨y,b,A0,S,hy,hb,ht,hS,hsize,hkeep⟩ := bounded hp hn he hw hA hr hm
  obtain ⟨L,hL,hk⟩ := Fuglede.Binary.enumerate S
  let n := S.card
  have hbound : ∀ k ∈ positions L n, k < a :=
    fun k h => mem_range.mp (hS ((hk k).mp h))
  have hsub : ∀ k < n, L k < a := fun k h =>
    hbound _ (List.mem_map.mpr ⟨k,List.mem_range.mpr h,rfl⟩)
  have hord : (positions L n).Pairwise (· < ·) :=
    List.pairwise_lt_range.map L (fun _ _ h => hL h)
  have hort (f : Choice (Fin (p^a))) :
      Orth (test p a A0 y L n (shrunk hp.pos L n (residues hp.pos a A) f)) := by
    have h := hkeep _ hbound hord (fun k h => (hk k).mpr h) (pull L f)
    have hlen : (positions L n).length = n := by simp [positions]
    have hx (i : X) : pack p (updated p (A i) (pull L f)) (positions L n) =
        packed p L f n (residues hp.pos a A i) := by
      rw [pack_mod p _ hbound]
      exact packed_eq (p:=p) hL f (residues hp.pos a A i) n
    simp only [shorter,hlen,hx] at h
    exact h
  refine ⟨y,b,A0,L,n,hy,hb,ht,hsize,hL,hsub,?_,?_⟩
  · intro W
    obtain ⟨f,_,hf⟩ := one_witness hp hm hL hsub (residues hp.pos a A) W
    exact ⟨_,hort f,fun h => (hf h).1⟩
  · intro D
    let : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨f,hf⟩ := Cover.product_lift hp hL hsub (coordinates p a w A) D
    refine ⟨_,hort f,?_⟩
    intro C htile
    apply crt_tiles ((hp.coprime_iff_not_dvd.mpr hw).pow_left a) he _
    apply hf C
    have hel : Cover.label (coordinates p a w A) = residues hp.pos a A := by
      funext i
      apply Fin.ext
      exact ZMod.val_natCast _ _
    unfold Cover.chosen
    rw [hel]
    exact htile

#print axioms active_count
#print axioms bounded
#print axioms trials

end Fuglede.Width



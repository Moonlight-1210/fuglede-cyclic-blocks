import FugledeBlocksTheorem
import FugledeProduct
import FugledeWitness

/-!
From ordinary cyclic row orthogonality to two tests on shorter spectra.
For each test family, or for each transverse factor, one short spectral
list suffices. The two witnesses are allowed to differ.
-/

noncomputable section
namespace Fuglede.Digits
open Matrix Finset Fuglede.Cyclic Fuglede.Blocks Fuglede.Switch

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {p a N w n : ℕ} {A B : X → ℕ} {L : ℕ → ℕ}

def residues (hp : 0 < p) (a : ℕ) (A : X → ℕ) (i : X) : Fin (p^a) :=
  ⟨A i % p^a, Nat.mod_lt _ (Nat.pow_pos hp)⟩

def coordinates (p a w : ℕ) (A : X → ℕ) (i : X) : ZMod (p^a) × ZMod w :=
  (↑(A i), ↑(A i))

omit [Fintype X] [DecidableEq X] in
theorem crt_tiles (hc : (p^a).Coprime w) (he : N = p^a*w)
    (E : Set (ZMod (p^a) × ZMod w)) (ht : Tiles (coordinates p a w A) E) :
    ∃ T : Set (ZMod N), Tiles (fun i => (A i : ZMod N)) T := by
  subst N
  let e := ZMod.chineseRemainder hc
  refine ⟨e ⁻¹' E,?_⟩
  intro t
  have h (i : X) : e (A i : ZMod (p^a*w)) = coordinates p a w A i := by
    rw [map_natCast]
    rfl
  simp only [Set.mem_preimage, map_sub, h]
  exact ht (e t)

omit [Fintype X] [DecidableEq X] in
theorem pack_mod (p : ℕ) (ks : List ℕ) (hk : ∀ k ∈ ks, k < a)
    (f : ℕ → ℕ → ℕ) (x : ℕ) :
    pack p (updated p x f) ks = pack p (updated p (x % p^a) f) ks := by
  apply pack_congr
  intro k h
  simp only [updated, digit_restrict _ _ _ _ (hk k h),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (hk k h).le)]

def testMatrix {hp : 0 < p} (R : Reduction hp a N w A B) (L : ℕ → ℕ) (n : ℕ)
    (V : X → Fin (p^n)) : Matrix X X ℂ :=
  kernel p n R.A0 (Fin.val ∘ V) (fun j => rpack p (other p a (R.y j)) (positions L n))

theorem test_orth {hp : 0 < p} (R : Reduction hp a N w A B)
    (hL : StrictMono L) (hsub : ∀ k < n, L k < a)
    (hd : ∀ g, g.1.val ∉ positions L n → R.d g = 0)
    (f : Choice (Fin (p^a))) :
    Orth (testMatrix R L n (shrunk hp L n (residues hp a A) f)) := by
  have hbound : ∀ k ∈ positions L n, k < a := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    exact hsub i (List.mem_range.mp hi)
  have hord : (positions L n).Pairwise (· < ·) :=
    List.pairwise_lt_range.map L (fun _ _ h => hL h)
  have h := (R.deletion (positions L n) hbound hord (pull L f)).1.mpr hd
  have hlen : (positions L n).length = n := by simp [positions]
  have he (i : X) : pack p (updated p (A i) (pull L f)) (positions L n) =
      packed p L f n (residues hp a A i) := by
    rw [pack_mod p _ hbound]
    exact packed_eq (p:=p) hL f (residues hp a A i) n
  simp only [shorter,hlen,he] at h
  exact h

/-- For any one prescribed family of mixed tests, a single actual short
spectrum detects all failures of that family and of the pure quota. -/
theorem cm_trial (hp : p.Prime) (hm : Fintype.card X ≠ 0)
    (R : Reduction hp.pos a N w A B)
    (hL : StrictMono L) (hsub : ∀ k < n, L k < a)
    (hd : ∀ g, g.1.val ∉ positions L n → R.d g = 0) (W : Set (X → ℂ)) :
    ∃ V : X → Fin (p^n), Orth (testMatrix R L n V) ∧
      (RowsCM p n V W → RowsCM p a (residues hp.pos a A) W) := by
  obtain ⟨f,_,hf⟩ := one_witness hp hm hL hsub (residues hp.pos a A) W
  exact ⟨_,test_orth R hL hsub hd f,fun h => (hf h).1⟩

/-- The short spectrum may depend on D. It is chosen before C. -/
theorem product_trial (hp : p.Prime) (he : N = p^a*w) (hw : ¬ p ∣ w)
    (R : Reduction hp.pos a N w A B)
    (hL : StrictMono L) (hsub : ∀ k < n, L k < a)
    (hd : ∀ g, g.1.val ∉ positions L n → R.d g = 0) (D : Set (ZMod w)) :
    ∃ V : X → Fin (p^n), Orth (testMatrix R L n V) ∧
      ∀ C : Set (ZMod (p^n)),
        Tiles (fun i => ((↑(V i).val : ZMod (p^n)), (↑(A i) : ZMod w))) (C ×ˢ D) →
        ∃ T : Set (ZMod N), Tiles (fun i => (A i : ZMod N)) T := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨f,hf⟩ := Cover.product_lift hp hL hsub (coordinates p a w A) D
  refine ⟨_,test_orth R hL hsub hd f,?_⟩
  intro C ht
  apply crt_tiles ((hp.coprime_iff_not_dvd.mpr hw).pow_left a) he _
  apply hf C
  have hel : Cover.label (coordinates p a w A) = residues hp.pos a A := by
    funext i
    apply Fin.ext
    exact ZMod.val_natCast _ _
  unfold Cover.chosen
  rw [hel]
  exact ht

private theorem short_positions (ks : List ℕ) (hlen : ks.length ≤ 1) :
    ∃ L : ℕ → ℕ, StrictMono L ∧ positions L ks.length = ks := by
  cases ks with
  | nil => exact ⟨id,strictMono_id,by simp [positions]⟩
  | cons k ks =>
    have h : ks = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst ks
    exact ⟨fun i => i+k,fun i j h => Nat.add_lt_add_right h k,by simp [positions]⟩

/-- One-prime reduction with both one-witness tests. The hypotheses on the
original pair are the native cyclic row sums and the size bound. -/
theorem short_trials (hp : p.Prime) (hbig : 2 < p) (hn : 0 < N)
    (he : N = p^a*w) (hw : ¬ p ∣ w) (hA : ∀ i, A i < N)
    (hr : rows (standard N) A B) (hm : Fintype.card X ≠ 0) (hs : Fintype.card X < p^2) :
    ∃ (R : Reduction hp.pos a N w A B) (L : ℕ → ℕ) (n : ℕ),
      n ≤ 1 ∧ StrictMono L ∧ (∀ k < n, L k < a) ∧
      (∀ W : Set (X → ℂ), ∃ V : X → Fin (p^n), Orth (testMatrix R L n V) ∧
        (RowsCM p n V W → RowsCM p a (residues hp.pos a A) W)) ∧
      ∀ D : Set (ZMod w), ∃ V : X → Fin (p^n), Orth (testMatrix R L n V) ∧
        ∀ C : Set (ZMod (p^n)),
          Tiles (fun i => ((↑(V i).val : ZMod (p^n)), (↑(A i) : ZMod w))) (C ×ˢ D) →
          ∃ T : Set (ZMod N), Tiles (fun i => (A i : ZMod N)) T := by
  obtain ⟨R⟩ := cyclic_reduction hp hbig hn he hw hA hr hm
  obtain ⟨ks,hlen,hk,_,hd,_⟩ := R.small hs
  obtain ⟨L,hL,hks⟩ := short_positions ks hlen
  have hsub : ∀ k < ks.length, L k < a := by
    intro k h
    apply hk
    rw [← hks]
    exact List.mem_map.mpr ⟨k,List.mem_range.mpr h,rfl⟩
  have hd' : ∀ g, g.1.val ∉ positions L ks.length → R.d g = 0 := by rw [hks]; exact hd
  exact ⟨R,L,ks.length,hlen,hL,hsub,cm_trial hp hm R hL hsub hd',
    product_trial hp he hw R hL hsub hd'⟩

#print axioms test_orth
#print axioms cm_trial
#print axioms product_trial
#print axioms short_trials
end Fuglede.Digits


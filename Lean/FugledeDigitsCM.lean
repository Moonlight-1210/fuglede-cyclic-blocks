import FugledeDigitsTheorem
import FugledeQuota

/-!
CM reflection for a selected list.  The transverse test family is arbitrary.
To use the usual conditions take the weights from transverse characters at
the relevant products of prime powers.
-/

noncomputable section
namespace Fuglede.Digits
open Finset Switch
variable {p a n R : ℕ} {I : Type*} [Fintype I]

def positions (L : ℕ → ℕ) (n : ℕ) := (List.range n).map L

def pull (L : ℕ → ℕ) (f : Choice (Fin R)) (k u : ℕ) : ℕ :=
  if hu : u < R then (f (Function.invFun L k) ⟨u,hu⟩).toNat else 0

theorem pack_append (p : ℕ) (x : ℕ → ℕ) (ks : List ℕ) (k : ℕ) :
    pack p x (ks ++ [k]) = pack p x ks + p^ks.length * x k := by
  induction ks with
  | nil => simp [pack]
  | cons l ls ih =>
    rw [List.cons_append, pack, ih, pack, List.length_cons, pow_succ']
    ring

theorem packed_eq {L : ℕ → ℕ} (hL : StrictMono L)
    (f : Choice (Fin R)) (x : Fin R) (n : ℕ) :
    pack p (updated p x.val (pull L f)) (positions L n) = packed p L f n x := by
  induction n with
  | zero => simp [positions,pack,packed]
  | succ n ih =>
    have he : positions L (n+1) = positions L n ++ [L n] := by
      simp [positions,List.range_succ]
    rw [he,pack_append,ih]
    have hlt : x.val % p^(L n) < R := lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
    simp only [positions,List.length_map,List.length_range,updated,pull,dif_pos hlt,
      Function.leftInverse_invFun hL.injective n,packed,sum_range_succ,pre]

theorem packed_bound (hp : 0 < p) (L : ℕ → ℕ)
    (f : Choice (Fin R)) (x : Fin R) (n : ℕ) : packed p L f n x < p^n := by
  induction n with
  | zero => simp [packed]
  | succ n ih =>
    let b := ((digit p (L n) x.val + (f n (pre p (L n) x)).toNat) % p)
    have hb : b < p := Nat.mod_lt _ hp
    have he : packed p L f (n+1) x = packed p L f n x + p^n*b := sum_range_succ _ _
    rw [he,pow_succ]
    calc
      _ < p^n + p^n*b := Nat.add_lt_add_right ih _
      _ = p^n * (b+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb

def shrunk (hp : 0 < p) (L : ℕ → ℕ) (n : ℕ) (A : I → Fin R)
    (f : Choice (Fin R)) (i : I) : Fin (p^n) :=
  ⟨packed p L f n (A i), packed_bound hp L f _ n⟩

theorem shrunk_sum (hp : 0 < p) (L : ℕ → ℕ) (n : ℕ) (A : I → Fin R)
    (f : Choice (Fin R)) (w : I → ℂ) (k : ℕ) (hk : k < n) :
    original p (shrunk hp L n A f) w k = compressed p L A w f k := by
  simp only [original, shrunk, compressed, packed_sum hp L f _ k n hk]

/-- Exact quota and the p-dependent part of the mixed conditions.
W is a chosen family of transverse weights. -/
def RowsCM (p n : ℕ) (A : I → Fin (p^n)) (W : Set (I → ℂ)) : Prop :=
  (∃ T : Finset ℕ, T.card = (Fintype.card I).factorization p ∧
    ∀ k ∈ T, k < n ∧ original p A (fun _ => 1) k = 0) ∧
  (∀ w ∈ W, ∀ k, k < n → original p A (fun _ => 1) k = 0 → original p A w k = 0)

theorem reflect_rows {L : ℕ → ℕ} (hp : p.Prime) (hm : Fintype.card I ≠ 0)
    (hL : StrictMono L) (hsub : ∀ i < n, L i < a)
    (A : I → Fin (p^a)) (W : Set (I → ℂ))
    (hcm : ∀ f, RowsCM p n (shrunk hp.pos L n A f) W) :
    RowsCM p a A W := by
  have hq : Quota p L A n := by
    intro f
    obtain ⟨T,ht,hT⟩ := (hcm f).1
    refine ⟨T, ht.ge, ?_⟩
    intro k hk
    obtain ⟨hkn,he⟩ := hT k hk
    exact ⟨hkn, (shrunk_sum hp.pos L n A f _ k hkn).symm.trans he⟩
  constructor
  · obtain ⟨T,ht,hT,ho,_⟩ := exact_zeros hp hm hL hq
    refine ⟨T.image L, by rw [card_image_of_injective _ hL.injective,ht],?_⟩
    intro k hk
    refine ⟨?_, (ho k).mpr hk⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact hsub j (hT j hj).1
  · intro w hw k _ hz
    apply reflect_all hp hm hL hq w _ k hz
    intro f l hl hzero
    rw [← shrunk_sum hp.pos L n A f w l hl]
    apply (hcm f).2 w hw l hl
    rw [shrunk_sum hp.pos L n A f _ l hl, hzero]

variable [DecidableEq I]

/-- The smaller-group assumption needs to hold only for row sets with
the fixed reduced column spectrum and the same transverse rows. -/
theorem shape_CM {L : ℕ → ℕ} (hp : p.Prime) (hm : Fintype.card I ≠ 0)
    (hL : StrictMono L) (hsub : ∀ i < n, L i < a)
    (A : I → Fin (p^a)) (Y : I → ℕ) (U : Matrix I I ℂ) (W : Set (I → ℂ))
    (ha : Flat U) (hu : Orth (kernel p a U (Fin.val ∘ A) Y))
    {c : ℂ} {d : Parent p a → ℕ} {r : Parent p a → Fin p → Fin p → ℕ}
    (hs : Shape (paths hp.pos a U (Fin.val ∘ A) Y) c d r)
    (hd : ∀ g, g.1.val ∉ positions L n → d g = 0)
    (hcm : ∀ V : I → Fin (p^n), Orth (kernel p n U (Fin.val ∘ V)
      (fun j => rpack p (other p a (Y j)) (positions L n))) → RowsCM p n V W) :
    RowsCM p a A W := by
  apply reflect_rows hp hm hL hsub A W
  intro f
  apply hcm
  have hbound : ∀ k ∈ positions L n, k < a := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    exact hsub i (List.mem_range.mp hi)
  have hord : (positions L n).Pairwise (· < ·) :=
    List.pairwise_lt_range.map L (fun _ _ h => hL h)
  have h := (simultaneous hp.one_lt hm ha hu hs (positions L n) hbound hord
    (pull L f)).1.mpr hd
  have hlen : (positions L n).length = n := by simp [positions]
  simp only [shorter,hlen,Function.comp_apply,packed_eq hL] at h
  exact h

#print axioms packed_eq
#print axioms reflect_rows
#print axioms shape_CM
end Fuglede.Digits


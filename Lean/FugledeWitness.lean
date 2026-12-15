import FugledeDigitsCM

/-! A single adaptive compression reflects the entire family of tests. -/
namespace Fuglede.Switch
open Finset Digits

variable {I : Type*} [Fintype I] {p a n : ℕ} {L : ℕ → ℕ}
variable {A : I → Fin (p^a)} {W : Set (I → ℂ)}

def safe (p : ℕ) (L : ℕ → ℕ) {R : ℕ} (A : I → Fin R)
    (w : I → ℂ) (k : ℕ) : Prop :=
  ∀ u, coefficient p L A w k u = 0

/-- The first test detects every failure of pure balance. At a balanced
level the second test detects failure of the whole mixed family. -/
def Detects (p n : ℕ) (L : ℕ → ℕ) {R : ℕ} (A : I → Fin R)
    (W : Set (I → ℂ)) (f : Choice (Fin R)) : Prop :=
  ∀ k < n, (compressed p L A (fun _ => 1) f k = 0 ↔ safe p L A (fun _ => 1) k) ∧
    (safe p L A (fun _ => 1) k →
      ((∀ w ∈ W, compressed p L A w f k = 0) ↔ ∀ w ∈ W, safe p L A w k))

theorem safe.all (hp : p.Prime) (hL : StrictMono L) {R : ℕ} {A : I → Fin R}
    {w : I → ℂ} {k : ℕ} (hs : safe p L A w k) (f : Choice (Fin R)) :
    compressed p L A w f k = 0 := by
  rw [compressed_eq hp hL]
  exact forced _ _ _ hs f

theorem detect_exists (hp : p.Prime) (hL : StrictMono L) {R : ℕ}
    (A : I → Fin R) (W : Set (I → ℂ)) (n : ℕ) :
    ∃ f, Detects p n L A W f := by
  classical
  let o : I → ℂ := fun _ => 1
  have chooseTest (k : ℕ) : ∃ w : I → ℂ,
      (¬safe p L A o k → w = o) ∧
      (safe p L A o k → ¬(∀ v ∈ W, safe p L A v k) → w ∈ W ∧ ¬safe p L A w k) := by
    by_cases ho : safe p L A o k
    · by_cases he : ∀ v ∈ W, safe p L A v k
      · exact ⟨o,fun _ => rfl,fun _ h => (h he).elim⟩
      push Not at he
      obtain ⟨w,hw,hw'⟩ := he
      exact ⟨w,fun h => (h ho).elim,fun _ _ => ⟨hw,hw'⟩⟩
    · exact ⟨o,fun _ => rfl,fun h => (ho h).elim⟩
  choose w hw using chooseTest
  let V := fun k => coefficient p L A (w k) k
  obtain ⟨f,hf⟩ := exact_pattern (tree hp L R) V n
  have probe (k : ℕ) (hk : k < n) :
      compressed p L A (w k) f k = 0 ↔ safe p L A (w k) k := by
    rw [compressed_eq hp hL]
    exact hf k hk
  refine ⟨f,?_⟩
  intro k hk
  refine ⟨⟨?_,fun h => safe.all hp hL h f⟩,fun ho => ⟨?_,?_⟩⟩
  · intro hz
    by_contra hn
    have hh := probe k hk
    rw [(hw k).1 hn] at hh
    exact hn (hh.mp hz)
  · intro hz
    by_contra hn
    obtain ⟨hmem,hbad⟩ := (hw k).2 ho hn
    exact hbad ((probe k hk).mp (hz _ hmem))
  · exact fun h v hv => safe.all hp hL (h v hv) f

theorem Detects.uniform (hp : p.Prime) (hm : Fintype.card I ≠ 0)
    (hL : StrictMono L) {f : Choice (Fin (p^a))}
    (hf : Detects p n L A W f) (hcm : RowsCM p n (shrunk hp.pos L n A f) W) :
    ∀ g, RowsCM p n (shrunk hp.pos L n A g) W := by
  obtain ⟨⟨T,ht,hT⟩,hw⟩ := hcm
  have good (k : ℕ) (hk : k ∈ T) :
      k < n ∧ safe p L A (fun _ => 1) k ∧ ∀ w ∈ W, safe p L A w k := by
    obtain ⟨hkn,hz⟩ := hT k hk
    have hs := (hf k hkn).1.mp ((shrunk_sum hp.pos L n A f _ k hkn).symm.trans hz)
    refine ⟨hkn,hs,((hf k hkn).2 hs).mp ?_⟩
    intro w hmem
    rw [← shrunk_sum hp.pos L n A f w k hkn]
    exact hw w hmem k hkn hz
  have hq : Quota p L A n := by
    intro g
    exact ⟨T,ht.ge,fun k hk => ⟨(good k hk).1,safe.all hp hL (good k hk).2.1 g⟩⟩
  obtain ⟨T',_,hT',_,hcomp⟩ := exact_zeros hp hm hL hq
  intro g
  constructor
  · refine ⟨T,ht,?_⟩
    intro k hk
    refine ⟨(good k hk).1,?_⟩
    rw [shrunk_sum hp.pos L n A g _ k (good k hk).1]
    exact safe.all hp hL (good k hk).2.1 g
  · intro w hmem k hk hzk
    rw [shrunk_sum hp.pos L n A g _ k hk] at hzk ⊢
    have hs : safe p L A (fun _ => 1) k := (hT' k ((hcomp g k hk).mp hzk)).2
    have hh : ∀ v ∈ W, compressed p L A v f k = 0 := by
      intro v hv
      rw [← shrunk_sum hp.pos L n A f _ k hk]
      apply hw v hv k hk
      rw [shrunk_sum hp.pos L n A f _ k hk]
      exact safe.all hp hL hs f
    exact safe.all hp hL (((hf k hk).2 hs).mp hh w hmem) g

theorem one_witness (hp : p.Prime) (hm : Fintype.card I ≠ 0)
    (hL : StrictMono L) (hsub : ∀ i < n, L i < a)
    (A : I → Fin (p^a)) (W : Set (I → ℂ)) :
    ∃ f, Detects p n L A W f ∧
      (RowsCM p n (shrunk hp.pos L n A f) W →
        RowsCM p a A W ∧ ∀ g, RowsCM p n (shrunk hp.pos L n A g) W) := by
  obtain ⟨f,hf⟩ := detect_exists hp hL A W n
  refine ⟨f,hf,fun h => ?_⟩
  have hu := hf.uniform hp hm hL h
  exact ⟨reflect_rows hp hm hL hsub A W hu,hu⟩

#print axioms detect_exists
#print axioms Detects.uniform
#print axioms one_witness
end Fuglede.Switch

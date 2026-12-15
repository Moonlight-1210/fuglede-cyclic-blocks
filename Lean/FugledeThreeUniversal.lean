import FugledeThreeFree
import FugledeWindow

/-! A common complement for arbitrary spectra of prime-power size
and its intersection with an arbitrary admissible window. -/
open Finset
namespace Fuglede.Three
open Cyclic Digits Window
variable {r e N : ℕ} [NeZero N]
variable {I K : Type*} [Fintype I] [Fintype K]

/-- Separate the r-part, retaining a binary component when r is odd.
For r=2 use an auxiliary prime of exponent zero. -/
structure Profile (N r : ℕ) where
  p : ℕ
  u : ℕ
  a : ℕ
  H : ℕ
  hp : p.Prime
  hpr : p ≠ r
  he : N = H*(p^u*r^a)
  ho : Odd H
  hc : H.Coprime (p^u*r^a)
  hd : H.Coprime r

theorem profile_exists (hr : r.Prime) : Nonempty (Profile N r) := by
  obtain ⟨a,T,hT,he⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne N) r hr.ne_one
  have hc := (hr.coprime_iff_not_dvd.mpr hT).symm
  by_cases h : r = 2
  · have ho : Odd T := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (h ▸ hT))
    exact ⟨⟨3,0,a,T,by decide,by omega,by rw [he,pow_zero,one_mul,mul_comm],
      ho,by rw [pow_zero,one_mul]; exact hc.pow_right a,hc⟩⟩
  have ht : T ≠ 0 := fun h => hT (h ▸ dvd_zero _)
  obtain ⟨u,H,hH,hE⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd ht 2 (by decide)
  have hc' := hc.of_dvd_left (show H ∣ T by rw [hE]; exact dvd_mul_left ..)
  have hb := (Nat.prime_two.coprime_iff_not_dvd.mpr hH).symm
  exact ⟨⟨2,u,a,H,Nat.prime_two,Ne.symm h,by rw [he,hE]; ring,
    Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hH),
    (hb.pow_right u).mul_right (hc'.pow_right a),hc'⟩⟩

/-- The exponent bound is a consequence of the row sums, including
when r does not divide N. -/
theorem exponent_bound (hr : r.Prime) (P : Profile N r)
    (F : Fin (r^e) → ℕ) (A : I → ℕ) (hA : ∀ i, A i < N)
    (hm : Fintype.card I = r^e) (hs : rows (standard N) A F) : e ≤ P.a := by
  classical
  let W := P.p^P.u*r^P.a
  have hw : 0 < W := Nat.mul_pos (pow_pos P.hp.pos _) (pow_pos hr.pos _)
  have hξ : IsPrimitiveRoot (standard W) W := Complex.isPrimitiveRoot_exp _ hw.ne'
  let J := Fintype.equivFinOfCardEq hm
  have hrow : rows (standard N) (fun i => A (J.symm i)) F :=
    fun i k hi => hs _ _ (fun h => hi (J.symm.injective h))
  have hcard : P.H.Coprime (Fintype.card (Fin (r^e))) := by
    rw [Fintype.card_fin]
    exact P.hd.pow_right e
  have hpj := odd_project (NeZero.pos N) P.he P.ho P.hc hcard
    (fun i => hA (J.symm i)) hrow (by rw [Fintype.card_fin]; exact (pow_pos hr.pos e).ne')
  have hnm := P.hp.coprime_iff_not_dvd.mp
    (((Nat.coprime_primes P.hp hr).mpr P.hpr).pow_right e)
  have hinj := other_prime_injective P.hp hnm hw rfl hr hξ _ _ hpj
  let code := fun i : Fin (r^e) =>
    (⟨A (J.symm i) % W % r^P.a,Nat.mod_lt _ (pow_pos hr.pos _)⟩ : Fin (r^P.a))
  have hi : Function.Injective code :=
    fun _ _ h => hinj (congrArg Fin.val h)
  have hle := Fintype.card_le_of_injective code hi
  rw [Fintype.card_fin,Fintype.card_fin] at hle
  exact (Nat.pow_le_pow_iff_right hr.one_lt).mp hle

/-- The set depends on the column list and modulus alone. -/
noncomputable def primeBox (hr : r.Prime) (F : Fin (r^e) → ℕ) : Set (ZMod N) :=
  let P := Classical.choice (profile_exists (N:=N) hr)
  {g | freeLabel P.p P.a hr F g = fun _ => ⟨0,hr.pos⟩}

/-- All spectra of an arbitrary prime-power list, with no residue
condition and no bound on the number of prime factors of N. -/
theorem prime_tiles (hr : r.Prime) (F : Fin (r^e) → ℕ)
    (A : I → ℕ) (hA : ∀ i, A i < N)
    (hm : Fintype.card I = r^e) (hs : rows (standard N) A F) :
    Tiles (fun i => (A i : ZMod N)) (primeBox hr F) := by
  let P := Classical.choice (profile_exists (N:=N) hr)
  have hle := exponent_bound hr P F A hA hm hs
  intro g
  have hbij := (free_capacity P.hp hr P.hpr (NeZero.pos N) P.he P.ho P.hc hle
    F A hA hs g).2 hm
  obtain ⟨i,hi⟩ := hbij.2 (fun _ => ⟨0,hr.pos⟩)
  exact ⟨i,hi,fun j hj => hbij.1 (Eq.trans hj hi.symm)⟩

/-- Unfold the tiling predicate into the ordinary sum map. -/
theorem prime_bijective (hr : r.Prime) (F : Fin (r^e) → ℕ)
    (A : I → ℕ) (hA : ∀ i, A i < N)
    (hm : Fintype.card I = r^e) (hs : rows (standard N) A F) :
    Function.Bijective (fun z : I × ↥(primeBox (N:=N) hr F) => (A z.1 : ZMod N) + z.2.val) :=
  (tiles_iff_bijective _ _).mp (prime_tiles hr F A hA hm hs)

omit [Fintype I] in
theorem prime_universal (hr : r.Prime) (F : Fin (r^e) → ℕ)
    (A : I → ℕ) (hA : ∀ i, A i < N) :
    UniversalOn A F (standard N) (primeBox (N:=N) hr F) := by
  intro T hT hs
  exact prime_tiles hr F (fun i : T => A i.val) (fun i => hA i.val)
    (hT.trans (Fintype.card_fin _)) hs

/-- A window factor of any size and a completely arbitrary final
prime-power factor share a single complement for all spectra. -/
theorem prime_intersection (hr : r.Prime) (F : Fin (r^e) → ℕ)
    (S : K → ℕ) (L : Finset (ZMod N)) (hl : Free (standard N) S L)
    (hL : Fintype.card K * L.card = N)
    (A : I → ℕ) (hA : ∀ i, A i < N)
    (ha : Fintype.card I = Fintype.card K * r^e)
    (hs : rows (standard N) A (sumList S F)) :
    Tiles (fun i => (A i : ZMod N)) ((L : Set (ZMod N)) ∩ primeBox hr F) := by
  apply intersection L hl _ hL (Complex.exp_ne_zero _) _ hs _ (prime_universal hr F A hA)
  · rw [Fintype.card_fin]
    exact ha
  · rw [Fintype.card_fin]
    exact (pow_pos hr.pos _).ne'

#print axioms exponent_bound
#print axioms prime_bijective
#print axioms prime_universal
#print axioms prime_intersection
end Fuglede.Three



import FugledeThreeFourier
import Mathlib.Data.ZMod.Basic

/-! Restricted rows at a rectangular pair of prime-power cuts. -/

open Finset Fuglede.Cyclic
namespace Fuglede.Three
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p q r h k a b R N D l t : ℕ} {ξ : ℂ}

/-- Restricting a cyclic Fourier matrix to one column prefix preserves
orthogonality when the opposite row labels are all distinct. -/
theorem restrict_rows (hp : p.Prime) (hn : 0 < N)
    (hN : N = D*p^l) (hd : p^h ∣ D) (hz : IsPrimitiveRoot ξ N)
    (A : X → ℕ) (B : Y → ℕ) (hA : ∀ i, A i < N) (hs : rows ξ A B)
    (hi : Function.Injective fun i => A i % p^h) (v : ℕ) :
    rows ξ A (fun y : fibre B (p^l) v => B y) := by
  classical
  intro i j hij
  have hni : (Fintype.card X:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have hh := opposite_sum hn hz hA hs hp hN hd (mt (@hi i j) hij) v
  simp only [fourier,back,Matrix.of_apply,← mul_div_assoc,← div_eq_mul_inv,← sum_div] at hh
  exact (Finset.sum_attach (fibre B (p^l) v) (fun y => (ξ^A i)^B y / (ξ^A j)^B y)).trans
    ((div_eq_zero_iff.mp hh).resolve_right hni)

/-- The second restriction is imposed on the first list, so its count
is literally the size of the joint class, with multiplicities. -/
abbrev Slice (B : Y → ℕ) (p q l t : ℕ) (u v : ℕ) :=
  ↥(fibre (fun y : fibre B (p^l) u => B y) (q^t) v)

/-- Strict rank bound on a row family from a full cyclic Fourier pair.
No orthogonality is assumed after either column restriction. -/
theorem rectangular_capacity
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpr : p < r) (hqr : ¬q ∣ r)
    (hn : 0 < N) (he : N = R*p^(h+l)*q^(k+t))
    (hR : Nat.Coprime R p) (hz : IsPrimitiveRoot ξ N)
    (A : X → ℕ) (B : Y → ℕ) (hA : ∀ i, A i < N)
    (hs : rows ξ A B) (hc : ∀ i j, A i % R = A j % R)
    (hP : Function.Injective fun i => A i % p^h)
    (hQ : Function.Injective fun i => A i % q^k)
    (u v : ℕ) (hsize : Fintype.card (Slice B p q l t u v) = r) :
    Fintype.card X < r := by
  have hp' : N = R*p^h*q^(k+t)*p^l := by rw [he,pow_add p]; ring
  have hq' : N = R*p^(h+l)*q^k*q^t := by rw [he,pow_add q]; ring
  have hp₁ : p^h ∣ R*p^h*q^(k+t) := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hq₁ : q^k ∣ R*p^(h+l)*q^k := dvd_mul_left ..
  let B₁ := fun y : fibre B (p^l) u => B y
  let B₂ := fun y : Slice B p q l t u v => B₁ y
  have hs₁ : rows ξ A B₁ := restrict_rows hp hn hp' hp₁ hz A B hA hs hP u
  have hs₂ : rows ξ A B₂ := restrict_rows hq hn hq' hq₁ hz A B₁ hA hs₁ hQ v
  let e := Fintype.equivFinOfCardEq hsize
  apply local_prime_capacity hp hq hr hpr hqr hn he hR hz A (fun y => B₂ (e.symm y)) hA _ hc
  intro i j hij
  exact (Equiv.sum_comp e.symm fun y => (ξ^A i)^B₂ y / (ξ^A j)^B₂ y).trans (hs₂ i j hij)

#print axioms rectangular_capacity





variable {c : ℕ}

/-- A pair of high or trivial orders at the first two primes. -/
def High (p h l x y : ℕ) : Prop :=
  x % p^h = y % p^h → x % p^(h+l) = y % p^(h+l)

def ZeroPair (ξ : ℂ) (B : Y → ℕ) (x y : ℕ) : Prop :=
  ∑ z, (ξ^x)^B z / (ξ^y)^B z = 0

/-- Three Fourier zero tests on the spectrum alone. The first excludes
high r-orders, the second excludes pure high orders, and the last is
the pair of incompatible-zero tests. There is no row list in the data. -/
structure ModeTests (ξ : ℂ) (B : Y → ℕ) (N p q r h l k t c : ℕ) : Prop where
  noHighR : ∀ x y, x < N → y < N → ZeroPair ξ B x y →
    High p h l x y → High q k t x y → x % r^c = y % r^c
  noPure : ∀ x y, x < N → y < N → ZeroPair ξ B x y →
    High p h l x y → High q k t x y → x % r^(c+1) = y % r^(c+1) →
    x % p^h ≠ y % p^h ∧ x % q^k ≠ y % q^k
  incompatible : ∀ x y u v s, x < N → y < N → u < N → v < N →
    ZeroPair ξ B x y → ZeroPair ξ B u v →
    x % r^(c+1) = y % r^(c+1) → x % q^k ≠ y % q^k →
    s < h → x % p^s = y % p^s → x % p^(s+1) ≠ y % p^(s+1) →
    u % r^c = v % r^c → u % r^(c+1) ≠ v % r^(c+1) →
    High q k t u v → u % p^(s+1) ≠ v % p^(s+1) →
    u % p^s ≠ v % p^s ∧ u % q^k = v % q^k

theorem split_point {x y : ℕ} (hd : x % p^h ≠ y % p^h) :
    ∃ s, s < h ∧ x % p^s = y % p^s ∧ x % p^(s+1) ≠ y % p^(s+1) := by
  have hex : ∃ i, x % p^i ≠ y % p^i := ⟨h,hd⟩
  have hle := Nat.find_min' hex hd
  have hne := Nat.find_spec hex
  have hn : Nat.find hex ≠ 0 := by intro hz; simp [hz,Nat.mod_one] at hne
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hs] at hne
  refine ⟨s,by omega,?_,hne⟩
  exact not_not.mp (Nat.find_min hex (by omega : s < Nat.find hex))

omit [Fintype X] in
/-- A cell in which an r-coordinate repeats is constant in that coordinate. -/
theorem rigid_cell (A : X → ℕ) (B : Y → ℕ) (hA : ∀ i, A i < N)
    (hs : rows ξ A B) (H : ModeTests ξ B N p q r h l k t c)
    (hP : ∀ i j, High p h l (A i) (A j))
    (hQ : ∀ i j, High q k t (A i) (A j))
    {i j : X} (hij : i ≠ j) (he : A i % r^(c+1) = A j % r^(c+1)) :
    ∀ z, A i % r^(c+1) = A z % r^(c+1) := by
  obtain ⟨hp',hq'⟩ := H.noPure _ _ (hA i) (hA j) (hs i j hij) (hP i j) (hQ i j) he
  obtain ⟨s,hl,he₀,he₁⟩ := split_point hp'
  intro z
  by_contra hne
  have hne' : A j % r^(c+1) ≠ A z % r^(c+1) := he ▸ hne
  have step (u : X) (hu : A u % r^(c+1) ≠ A z % r^(c+1))
      (hu' : A u % p^(s+1) ≠ A z % p^(s+1)) :
      A u % p^s ≠ A z % p^s ∧ A u % q^k = A z % q^k := by
    have huz : u ≠ z := fun e => hu (by rw [e])
    have hR := H.noHighR _ _ (hA u) (hA z) (hs u z huz) (hP u z) (hQ u z)
    exact H.incompatible _ _ _ _ s (hA i) (hA j) (hA u) (hA z) (hs i j hij)
      (hs u z huz) he hq' hl he₀ he₁ hR hu (hQ u z) hu'
  have hlow : A i % p^s ≠ A z % p^s := by
    by_cases h : A i % p^(s+1) = A z % p^(s+1)
    · rw [he₀]
      exact (step j hne' (fun eq => he₁ (h.trans eq.symm))).1
    · exact (step i hne h).1
  have hf (u : X) (hu : A u % p^s ≠ A z % p^s) : A u % p^(s+1) ≠ A z % p^(s+1) :=
    fun h => hu (Nat.ModEq.of_dvd (pow_dvd_pow p (Nat.le_succ s)) h)
  have hi := (step i hne (hf i hlow)).2
  have hj := (step j hne' (hf j (he₀ ▸ hlow))).2
  exact hq' (hi.trans hj.symm)

#print axioms rigid_cell



variable [NeZero N]

/-- A leading digit block of width w with d possible lower words. -/
def label (d w : ℕ) (hw : 0 < w) (g : ZMod N) : Fin w :=
  ⟨g.val / d % w, Nat.mod_lt _ hw⟩

theorem translated_residue {d x y : ℕ} (hd : d ∣ N) (g : ZMod N) :
    (g - x).val % d = (g - y).val % d ↔ x % d = y % d := by
  let F := ZMod.castHom hd (ZMod d)
  have he (z : ZMod N) : (z.val : ZMod d) = F z := by
    rw [← map_natCast F z.val, ZMod.natCast_zmod_val]
  change (g-(x:ZMod N)).val ≡ (g-(y:ZMod N)).val [MOD d] ↔ x ≡ y [MOD d]
  rw [← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff,he,he,
    map_sub,map_sub,map_natCast,map_natCast,sub_right_inj]

theorem translated_label {d w x y : ℕ} (hw : 0 < w) (hd : d*w ∣ N) (g : ZMod N)
    (hl : label d w hw (g-(x:ZMod N)) = label d w hw (g-(y:ZMod N))) (hh : x % d = y % d) :
    x % (d*w) = y % (d*w) := by
  have hs := (translated_residue (dvd_trans (dvd_mul_right d w) hd) g).mpr hh
  rw [← translated_residue hd g,Nat.mod_mul,Nat.mod_mul (x := (g-(y:ZMod N)).val),hs]
  rw [show (g-(x:ZMod N)).val / d % w = (g-(y:ZMod N)).val / d % w from congrArg Fin.val hl]

theorem component_capacity
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpr : p < r) (hqr : ¬q ∣ r)
    (hn : 0 < N) (he : N = r^(c+1)*p^(h+l)*q^(k+t))
    (hz : IsPrimitiveRoot ξ N)
    (A : X → ℕ) (B : Y → ℕ) (hA : ∀ i, A i < N)
    (hs : rows ξ A B) (H : ModeTests ξ B N p q r h l k t c)
    (hP : ∀ i j, High p h l (A i) (A j))
    (hQ : ∀ i j, High q k t (A i) (A j))
    (u v : ℕ) (hsize : Fintype.card (Slice B p q l t u v) = r) (g : ZMod N) :
    Fintype.card X ≤ r ∧ (Fintype.card X = r →
      Function.Injective (fun i => label (r^c) r hr.pos (g - (A i:ZMod N)))) := by
  by_cases ht : Function.Injective (fun i => label (r^c) r hr.pos (g - (A i:ZMod N)))
  · exact ⟨(Fintype.card_le_of_injective _ ht).trans_eq (Fintype.card_fin _),fun _ => ht⟩
  unfold Function.Injective at ht
  push Not at ht
  obtain ⟨i,j,hL,hne⟩ := ht
  have hR := H.noHighR _ _ (hA i) (hA j) (hs i j hne) (hP i j) (hQ i j)
  have hd : r^c*r ∣ N := by
    rw [← pow_succ,he]
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have hh := translated_label hr.pos hd g hL hR
  rw [← pow_succ] at hh
  have he' := rigid_cell A B hA hs H hP hQ hne hh
  have hall (x y) := (he' x).symm.trans (he' y)
  have hdif (x y) (hxy : x ≠ y) := H.noPure _ _ (hA x) (hA y) (hs x y hxy)
    (hP x y) (hQ x y) (hall x y)
  have hc := rectangular_capacity hp hq hr hpr hqr hn he
    (((Nat.coprime_primes hr hp).mpr hpr.ne.symm).pow_left _)
    hz A B hA hs hall
    (fun {i j} h => Classical.byContradiction fun hne => (hdif i j hne).1 h)
    (fun {i j} h => Classical.byContradiction fun hne => (hdif i j hne).2 h) u v hsize
  exact ⟨hc.le,fun eq => (hc.ne eq).elim⟩

#print axioms component_capacity




/-- Packing equality for arbitrary finite fibres. -/
theorem packing_bounds {W : Type*} [Fintype W] [DecidableEq W]
    (f : X → W) (z : X → Fin r)
    (hm : Fintype.card X = Fintype.card W * r)
    (hall : ∀ w, Fintype.card {x // f x = w} ≤ r ∧
      (Fintype.card {x // f x = w} = r → Function.Injective
        (fun i : {x // f x = w} => z i))) :
    Function.Bijective (fun x => (f x,z x)) := by
  have hsum : (∑ w, Fintype.card {x // f x = w}) = ∑ _ : W, r := by
    rw [← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv f),
      hm,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  have heq (w : W) : Fintype.card {x // f x = w} = r := by
    by_contra h
    exact (sum_lt_sum (s := univ) (f := fun y => Fintype.card {x // f x = y})
      (g := fun _ => r) (fun y _ => (hall y).1)
      ⟨w,mem_univ _,lt_of_le_of_ne (hall w).1 h⟩).ne hsum
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by rw [Fintype.card_prod,Fintype.card_fin,hm]⟩
  intro a b h
  obtain ⟨hf,hg⟩ := Prod.mk.inj h
  have he : (⟨a,hf⟩ : {x // f x = f b}) = ⟨b,rfl⟩ := (hall (f b)).2 (heq _) hg
  exact congrArg Subtype.val he

def words (h k l t c : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (g : ZMod N) : (Fin (p^l) × Fin (q^t)) × Fin r :=
  ((label (p^h) (p^l) (pow_pos hp.pos l) g, label (q^k) (q^t) (pow_pos hq.pos t) g),
    label (r^c) r hr.pos g)

/-- The common complement conclusion for a given spectrum satisfying the
three arithmetic mode tests. The row data enter only as cyclic Fourier sums. -/
theorem spectral_box
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpr : p < r) (hqr : ¬q ∣ r)
    (hn : 0 < N) (he : N = r^(c+1)*p^(h+l)*q^(k+t))
    (hz : IsPrimitiveRoot ξ N)
    (B : Y → ℕ) (H : ModeTests ξ B N p q r h l k t c)
    (u v : ℕ) (hsize : Fintype.card (Slice B p q l t u v) = r)
    (A : X → ℕ) (hA : ∀ i, A i < N) (hm : Fintype.card X = p^l*q^t*r)
    (hs : rows ξ A B) :
    Function.Bijective (fun z : X × {u : ZMod N //
      words h k l t c hp hq hr u = words h k l t c hp hq hr (0 : ZMod N)} =>
      (A z.1 : ZMod N) + z.2.1) := by
  apply tiles_of_translated_labels (fun i => (A i : ZMod N)) (words h k l t c hp hq hr)
    (words h k l t c hp hq hr (0 : ZMod N))
  intro g
  let f := fun i => (words h k l t c hp hq hr (g - (A i : ZMod N))).1
  let z := fun i => label (r^c) r hr.pos (g - (A i : ZMod N))
  apply packing_bounds f z (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hm])
  intro w
  let S := {i // f i = w}
  let C := fun i : S => A i
  have hs' : rows ξ C B := fun i j h => hs i j (fun e => h (Subtype.ext e))
  have hp' : p^h*p^l ∣ N := by
    rw [← pow_add,he]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hq' : q^k*q^t ∣ N := by rw [← pow_add,he]; exact dvd_mul_left ..
  have hP (i j : S) : High p h l (C i) (C j) := by
    have hl := (Prod.mk.inj (i.property.trans j.property.symm)).1
    intro hlow
    rw [pow_add]
    exact translated_label (pow_pos hp.pos l) hp' g hl hlow
  have hQ (i j : S) : High q k t (C i) (C j) := by
    have hl := (Prod.mk.inj (i.property.trans j.property.symm)).2
    intro hlow
    rw [pow_add]
    exact translated_label (pow_pos hq.pos t) hq' g hl hlow
  exact component_capacity hp hq hr hpr hqr hn he hz C B (fun i => hA i) hs'
    H hP hQ u v hsize g

#print axioms spectral_box
end Fuglede.Three

import FugledeWitness
import FugledeCyclic

/-! A complete-residue test for lists over a prime power. -/
namespace Fuglede.Cover
open Finset Cyclic Digits Switch
variable {I : Type*} [Fintype I] {p n k : ℕ}

theorem all_modes (hp : p.Prime) (x : I → ℕ)
    (h : ∀ k < n, ∑ i, root p (k+1) ^ x i = 0)
    (t : ℕ) (ht : t < p^n) (hne : t ≠ 0) :
    ∑ i, (root p n ^ t) ^ x i = 0 := by
  induction n generalizing t with
  | zero => rw [pow_zero] at ht; omega
  | succ n ih =>
    by_cases hd : p ∣ t
    · obtain ⟨u,rfl⟩ := hd
      rw [pow_succ'] at ht
      have hu := Nat.lt_of_mul_lt_mul_left ht
      have he := root_lower hp.pos n 1
      rw [pow_one] at he
      rw [pow_mul,he]
      exact ih (fun k hk => h k (by omega)) u hu (fun h' => hne (by rw [h',mul_zero]))
    · have hcop := (hp.coprime_iff_not_dvd.mpr hd).pow_left (n+1)
      exact transport (pow_pos hp.pos (n+1)) (root_primitive hp.pos _) x
        (one_ne_zero : (1:ℕ) ≠ 0) hne (by rw [Nat.gcd_one_right]; exact hcop)
        (by simpa only [pow_one] using h n (by omega))

theorem complete (hp : p.Prime) [NeZero (p^n)] (x : I → ℕ)
    (hm : Fintype.card I = p^n) (h : ∀ k < n, ∑ i, root p (k+1) ^ x i = 0) :
    Function.Bijective (fun i => (x i : ZMod (p^n))) := by
  rw [Fintype.bijective_iff_surjective_and_card, ZMod.card]
  refine ⟨?_,hm⟩
  intro y
  by_contra hno
  have hnil : univ.filter (fun i => x i % p^n = y.val % p^n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    apply hno
    exact ⟨i,ZMod.val_injective _ (by
      rw [ZMod.val_natCast]
      exact (mem_filter.mp hi).2.trans (Nat.mod_eq_of_lt y.val_lt))⟩
  have hd := pow_pos hp.pos n
  have he := filter_fourier hd (root_primitive hp.pos n) x (fun _ => 1) y.val
  rw [hnil,sum_empty,mul_zero,sum_eq_single 0] at he
  · have hne : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm ▸ hd.ne')
    simp only [pow_zero, one_pow, div_one, sum_const, card_univ,
      nsmul_eq_mul,mul_one] at he
    exact hne he.symm
  · intro t ht ht'
    simp only [one_mul, all_modes hp x h t (mem_range.mp ht) ht',zero_div]
  · exact fun hnot => (hnot (mem_range.mpr hd)).elim

theorem mod_power (hp : p.Prime) (hk : k < n) (z : ℕ) :
    root p (k+1) ^ (z % p^n) = root p (k+1) ^ z := by
  have he : root p (k+1) ^ (p^n) = 1 :=
    ((root_primitive hp.pos _).pow_eq_one_iff_dvd _).mpr (Nat.pow_dvd_pow p hk)
  exact (pow_eq_pow_mod z he).symm

theorem complete_zero (hp : p.Prime) [NeZero (p^n)] (x : I → ℕ)
    (hb : Function.Bijective (fun i => (x i : ZMod (p^n)))) (hk : k < n) :
    ∑ i, root p (k+1) ^ x i = 0 := by
  let z := root p (k+1)
  let f : ZMod (p^n) → ℂ := fun y => z ^ y.val
  rw [Fintype.sum_bijective _ hb _ f (fun i => by
    unfold f z
    rw [ZMod.val_natCast,mod_power hp hk])]
  have h : (∑ y, f y) * z = ∑ y, f y := by
    rw [sum_mul]
    apply Fintype.sum_equiv (Equiv.addRight (1 : ZMod (p^n)))
    intro y
    change z ^ y.val * z = z ^ (y+1).val
    rw [← pow_succ]
    have hval : (y+1).val = (y.val + 1) % (p^n) := by
      rw [← ZMod.val_natCast,Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one]
    rw [hval]
    exact (mod_power hp hk _).symm
  have hn : z ≠ 1 := (root_primitive hp.pos (k+1)).ne_one
    (one_lt_pow₀ hp.one_lt (by omega))
  exact (mul_eq_zero.mp (show (∑ y, f y) * (z-1) = 0 by rw [mul_sub,mul_one,h,sub_self])).resolve_right
    (sub_ne_zero.mpr hn)

#print axioms complete
#print axioms complete_zero

noncomputable section
variable {R : ℕ} {L : ℕ → ℕ}

def code (p : ℕ) (L : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ) (x : Fin R) : ℕ :=
  pack p (updated p x.val f) (positions L n)

theorem step_code (x : Fin R) (f : ℕ → ℕ → ℕ) (k : ℕ) :
    code p L f (k+1) x = code p L f k x + p^k * updated p x.val f (L k) := by
  unfold code
  rw [show positions L (k+1) = positions L k ++ [L k] by simp [positions,List.range_succ],
    pack_append]
  simp [positions]

theorem code_pre (hL : StrictMono L) (f : ℕ → ℕ → ℕ) (x : Fin R) (k : ℕ) :
    code p L f k (pre p (L k) x) = code p L f k x := by
  apply pack_congr
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  have h := hL (List.mem_range.mp hi)
  unfold updated
  rw [digit_pre h]
  simp only [pre, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p h.le)]

theorem truncate_code (hp : p.Prime) (f : ℕ → ℕ → ℕ) (x : Fin R) (hk : k < n) :
    root p (k+1) ^ code p L f n x = root p (k+1) ^ code p L f (k+1) x := by
  induction n, hk using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have he : ∀ a : ℕ, root p (k+1) ^ (p^n * a) = 1 :=
      fun a => ((root_primitive hp.pos _).pow_eq_one_iff_dvd _).mpr
        (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p h) a)
    rw [step_code x f n,pow_add,he,mul_one,ih]

theorem any_shift (hp : p.Prime) (hL : StrictMono L) (A : I → Fin R)
    (w : I → ℂ) (f : ℕ → ℕ → ℕ) (hk : k < n) (hs : safe p L A w k) :
    ∑ i, root p (k+1) ^ code p L f n (A i) * w i = 0 := by
  let a (u : Fin R) := root p (k+1) ^ code p L f k u * root p 1 ^ f (L k) u.val
  have hzero : ∑ u, a u * coefficient p L A w k u = 0 := by
    simp [show ∀ u, coefficient p L A w k u = 0 from hs]
  rw [collect] at hzero
  refine Eq.trans ?_ hzero
  apply Fintype.sum_congr
  intro i
  unfold a
  rw [truncate_code hp f _ hk,step_code,code_pre hL]
  simp only [updated, pre, pow_add, root_digit hp]
  ring

def weight (S : Finset I) (i : I) : ℂ := by
  classical
  exact if i ∈ S then 1 else 0

theorem weight_eq (S : Finset I) (f : I → ℂ) :
    ∑ i, f i * weight S i = ∑ i : S, f i.val := by
  classical
  rw [← sum_subtype S (fun _ => Iff.rfl) f, ← univ_inter S, ← filter_mem_eq_inter]
  simp [weight]

/-- At each retained digit choose just one slice that might lose its
p-character. All slices that vanish in the aggregate then vanish for
every choice of digit translations. -/
theorem priority (hp : p.Prime) (hL : StrictMono L) (A : I → Fin R)
    (S : Set (Finset I)) (n : ℕ) :
    ∃ f : Choice (Fin R), ∀ k < n,
      (∀ T ∈ S, ∑ i : T, root p (k+1) ^ packed p L f n (A i.val) = 0) →
      (∀ T ∈ S, ∀ g, ∑ i : T, root p (k+1) ^ code p L g n (A i.val) = 0) := by
  classical
  let W := weight '' S
  have chooseTest (k : ℕ) : ∃ w : I → ℂ,
      (¬(∀ v ∈ W, safe p L A v k) → w ∈ W ∧ ¬safe p L A w k) := by
    by_cases he : ∀ v ∈ W, safe p L A v k
    · exact ⟨0, fun h => (h he).elim⟩
    push Not at he
    obtain ⟨w,hw,hw'⟩ := he
    exact ⟨w,fun _ => ⟨hw,hw'⟩⟩
  choose w hw using chooseTest
  let V := fun k => coefficient p L A (w k) k
  obtain ⟨f,hf⟩ := exact_pattern (tree hp L R) V n
  refine ⟨f,?_⟩
  intro k hk hz T hT g
  have hall : ∀ v ∈ W, safe p L A v k := by
    by_contra h
    obtain ⟨hw',hbad⟩ := hw k h
    apply hbad
    have he : compressed p L A (w k) f k = 0 := by
      obtain ⟨U,hu,he⟩ := hw'
      rw [← he]
      unfold compressed
      rw [weight_eq U (fun i => root p (k+1) ^ packed p L f (k+1) (A i))]
      have h0 := hz U hu
      simp_rw [packed_sum hp.pos L f _ k n hk] at h0
      exact h0
    rw [compressed_eq hp hL] at he
    exact (hf k hk).mp he
  rw [← weight_eq T (fun i => root p (k+1) ^ code p L g n (A i))]
  exact any_shift hp hL A _ g hk (hall _ ⟨T,hT,rfl⟩)

#print axioms any_shift
#print axioms priority

variable {J : Type*} [Fintype J]

/-- A labelled list C of translations for a family of slices S. -/
def Shared (b : ℕ) (S : Set (Finset I)) (x : I → ℕ) (C : J → ℕ) : Prop :=
  ∀ T ∈ S, Function.Bijective (fun z : T × J => ((x z.1.val + C z.2 : ℕ) : ZMod b))

omit [Fintype I] in
theorem split_sum (z : ℂ) (x : I → ℕ) (C : J → ℕ) (T : Finset I) :
    ∑ t : T × J, z ^ (x t.1.val + C t.2) =
    (∑ i : T, z ^ x i.val) * ∑ j, z ^ C j := by
  rw [Fintype.sum_prod_type,sum_mul]
  simp only [pow_add,mul_sum]

/-- A single binary choice, independent of C, transfers every common
complement to *all* translated digit selections. -/
theorem common_witness (hp : p.Prime) [NeZero (p^n)] (hL : StrictMono L)
    (A : I → Fin R) (S : Set (Finset I)) :
    ∃ f : Choice (Fin R), ∀ (K : Type) [Fintype K] (C : K → ℕ),
    Shared (p^n) S (fun i => packed p L f n (A i)) C →
    ∀ g, Shared (p^n) S (fun i => code p L g n (A i)) C := by
  obtain ⟨f,hf⟩ := priority hp hL A S n
  refine ⟨f,?_⟩
  intro K _ C hc g T ht
  have hm := (Fintype.bijective_iff_surjective_and_card _).mp (hc T ht) |>.2
  rw [ZMod.card] at hm
  apply complete hp _ hm
  intro k hk
  rw [split_sum _ (fun i => code p L g n (A i)) C T]
  by_cases hz : ∑ j, root p (k+1) ^ C j = 0
  · rw [hz,mul_zero]
  apply mul_eq_zero_of_left
  apply hf k hk _ T ht g
  intro E he
  have hh := complete_zero hp _ (hc E he) hk
  rw [split_sum _ (fun i => packed p L f n (A i)) C E] at hh
  exact (mul_eq_zero.mp hh).resolve_right hz

#print axioms common_witness
end
end Fuglede.Cover

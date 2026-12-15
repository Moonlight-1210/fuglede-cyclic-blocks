import FugledeThreeMixed

/-! A full transversal modulo s times an r-power. -/
namespace Fuglede.Three
open Finset Cyclic Digits
variable {N p q r s h a e u : ℕ} {ξ : ℂ}
variable {I : Type*} [Fintype I]

/-- Restrict to the low r^e class zero. It has a single point in each
s residue. -/
theorem restrict_transversal (hr : r.Prime)
    (hn : 0 < N) (hz : IsPrimitiveRoot ξ N) (he : N = p^u*r^(a+e)*s)
    (F : Fin (r^e) × Fin s → ℕ) (hf : ∀ i j, F (i,j) % r^e = i.val)
    (A : I → ℕ) (hA : ∀ i, A i < N) (hs : rows ξ A F)
    {x y : I} (hxy : A x % r^a ≠ A y % r^a) :
    ZeroPair ξ (fun z => F (⟨0,pow_pos hr.pos _⟩,z)) (A x) (A y) := by
  classical
  have hN : N = p^u*r^a*s*r^e := by rw [he,pow_add]; ring
  have h := opposite_sum hn hz hA hs hr hN
    (dvd_mul_of_dvd_left (dvd_mul_left _ (p^u)) s) hxy 0
  simp only [fourier,back,Matrix.of_apply,←mul_div_assoc,←div_eq_mul_inv,←sum_div] at h
  have hx : (Fintype.card I:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  have ht := (div_eq_zero_iff.mp h).resolve_right hx
  unfold fibre at ht
  rw [sum_filter,Fintype.sum_prod_type,
    Fintype.sum_eq_single (⟨0,pow_pos hr.pos e⟩ : Fin (r^e))] at ht
  · simpa only [hf,Nat.zero_mod,ite_true,ZeroPair] using ht
  · intro i hi
    simp [hf,Nat.zero_mod,show i.val ≠ 0 from (fun h => hi (Fin.ext h))]

/-- A pair of the same s colour at an r split forces variation among
the s columns at the opposite prefix. -/
theorem split_variation (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (hps : ¬p ∣ s) (hn : 0 < N) (hz : IsPrimitiveRoot ξ N)
    (he : N = p^u*r^a*s)
    (F : Fin s → ℕ) {x y : ℕ} (hxy : ZeroPair ξ F x y)
    (hx : x % s = y % s) (hsr : s.Coprime r)
    (ha : a = h+(q+1)) (hl : x % r^h = y % r^h) :
    ∃ i j, F i % r^(q+1) ≠ F j % r^(q+1) := by
  have hpow : (ξ^x / ξ^y)^(r^(q+1)*p^u) = 1 := by
    have hd : N = r^(q+1)*p^u*(s*r^h) := by rw [he,ha,pow_add]; ring
    apply (diff_unity hn hz (Nat.mul_pos hs.pos (pow_pos hr.pos h)) hd x y).mpr
    exact (Nat.modEq_and_modEq_iff_modEq_mul (hsr.pow_right h)).mp ⟨hx,hl⟩
  exact column_varies hp hps hs.pos (pow_ne_zero _ hr.ne_zero) hpow F
    (by simpa only [ZeroPair,div_pow] using hxy)

/-- A pair of distinct s colours at the same or an earlier split forces
constancy of that prefix on exactly the same columns. -/
theorem split_constancy (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (hsp : s.Coprime p) (hsr : s.Coprime r)
    (hn : 0 < N) (hz : IsPrimitiveRoot ξ N)
    (he : N = p^u*r^a*s)
    (F : Fin s → ℕ) (hf : ∀ i, F i % s = i.val)
    {x y : ℕ} (hy : y < N) (hxy : ZeroPair ξ F x y)
    (hx : x % s ≠ y % s) (ha : a = h+(q+1))
    (hl : x % r^(h+1) ≠ y % r^(h+1)) :
    ∀ i j, F i % r^(q+1) = F j % r^(q+1) := by
  have hk : 0 < p^u*r^a := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hr.pos _)
  have hw : IsPrimitiveRoot (ξ^s) (p^u*r^a) := hz.pow hn (he.trans (mul_comm ..))
  have hge : N = p^u*r^a*s^(0+1) := by simpa using he
  have hh := galois_digit hs hn hz hge ((hsp.pow_right _).mul_right (hsr.pow_right _))
    F hf hy (by simp [Nat.mod_one]) (by simpa using hx) hxy
  obtain ⟨b,hb,h₀,h₁⟩ := split_point hl
  have hba : a = b+(a-1-b+1) := by omega
  obtain ⟨j,hj⟩ := split_order hp hr hk rfl hw hba h₀ h₁
  have hpos := Nat.mul_pos (pow_pos hp.pos j) (pow_pos hr.pos (a-1-b+1))
  intro i t
  have h := hh i t
  rw [←pow_mul,←pow_mul,mul_comm (F i),mul_comm (F t),pow_mul,pow_mul _ s,
    div_pow (ξ^x) (ξ^y) s,←pow_mul ξ x s,←pow_mul ξ y s,mul_comm x s,mul_comm y s,
    pow_mul ξ s x,pow_mul ξ s y] at h
  have hd : r^(q+1) ∣ p^j*r^(a-1-b+1) :=
    dvd_mul_of_dvd_right (pow_dvd_pow r (by omega)) _
  exact Nat.ModEq.of_dvd hd ((scalar_inj hpos hj _ _).mp h)

#print axioms restrict_transversal
#print axioms split_variation
#print axioms split_constancy



omit [Fintype I] in
/-- In a fixed top r-word, a repeated s residue forces every row
to have that residue. -/
theorem force_colour (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (hsp : s.Coprime p) (hsr : s.Coprime r)
    (hn : 0 < N) (hz : IsPrimitiveRoot ξ N)
    (he : N = p^u*r^(a+e)*s)
    (F : Fin s → ℕ) (hf : ∀ i, F i % s = i.val)
    (A : I → ℕ) (hA : ∀ i, A i < N)
    (hh : ∀ i j, A i % r^a ≠ A j % r^a → ZeroPair ξ F (A i) (A j))
    {x y : I} (hxy : A x % r^a ≠ A y % r^a)
    (hc : A x % s = A y % s) :
    ∀ z, A x % s = A z % s := by
  obtain ⟨k,hk,h₀,h₁⟩ := split_point hxy
  let m := a+e-1-k
  have hm : a+e = k+(m+1) := by unfold m; omega
  obtain ⟨i,j,hij⟩ := split_variation hp hr hs (hp.coprime_iff_not_dvd.mp hsp.symm)
    hn hz he F (hh x y hxy) hc hsr hm h₀
  intro z
  by_contra h
  have step (w : I) (hw : A w % s ≠ A z % s)
      (hw' : A w % r^(k+1) ≠ A z % r^(k+1)) : False := by
    have hv : A w % r^a ≠ A z % r^a :=
      fun eq => hw' (Nat.ModEq.of_dvd (pow_dvd_pow r hk) eq)
    exact hij (split_constancy hp hr hs hsp hsr hn hz he F hf (hA z) (hh w z hv) hw hm hw' i j)
  by_cases hg : A x % r^(k+1) = A z % r^(k+1)
  · exact step y (hc ▸ h) (fun hy => h₁ (hg.trans hy.symm))
  · exact step x h hg

#print axioms force_colour


variable [NeZero N]

/-- A single leading-word cell has capacity s. A duplicate residue
would make the cell a strict packing in the two-prime quotient. -/
theorem transversal_cell (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (hps : p < s) (hpr : p ≠ r) (hsr : s.Coprime r)
    (hn : 0 < N) (hz : IsPrimitiveRoot ξ N) (he : N = p^u*r^(a+e)*s)
    (F : Fin (r^e) × Fin s → ℕ) (hf : ∀ i j, F (i,j) % r^e = i.val)
    (hf' : ∀ i j, F (i,j) % s = j.val)
    (A : I → ℕ) (hA : ∀ i, A i < N) (ho : rows ξ A F)
    (hP : ∀ i j, High r a e (A i) (A j)) (g : ZMod N) :
    Fintype.card I ≤ s ∧ (Fintype.card I = s →
      Function.Injective (fun i => (⟨(g-(A i : ZMod N)).val % s,
        Nat.mod_lt _ hs.pos⟩ : Fin s))) := by
  let colour (i : I) := (⟨(g-(A i : ZMod N)).val % s,Nat.mod_lt _ hs.pos⟩ : Fin s)
  by_cases ht : Function.Injective colour
  · exact ⟨(Fintype.card_le_of_injective _ ht).trans_eq (Fintype.card_fin _),fun _ => ht⟩
  unfold Function.Injective at ht
  push Not at ht
  obtain ⟨x,y,hL,hne⟩ := ht
  have hsp := (Nat.coprime_primes hs hp).mpr hps.ne.symm
  have hd : s ∣ N := by rw [he]; exact dvd_mul_left ..
  have hc : A x % s = A y % s := (translated_residue hd g).mp (congrArg Fin.val hL)
  let B := fun z => F (⟨0,pow_pos hr.pos e⟩,z)
  have hh (i j) (h : A i % r^a ≠ A j % r^a) : ZeroPair ξ B (A i) (A j) :=
    restrict_transversal hr hn hz he F hf A hA ho h
  have hsep (i j) (hij : i ≠ j) (hsame : A i % s = A j % s) :
      A i % r^a ≠ A j % r^a := by
    intro h
    have hred := (Nat.modEq_and_modEq_iff_modEq_mul (hsr.pow_right (a+e))).mp
      (show A i ≡ A j [MOD s] ∧ A i ≡ A j [MOD r^(a+e)] from ⟨hsame,hP i j h⟩)
    have he' : N = p^u*(s*r^(a+e)) := by rw [he]; ring
    have hpow := (diff_unity hn hz (Nat.mul_pos hs.pos (pow_pos hr.pos _)) he' _ _).mpr hred
    have hdiv : p ∣ r^e*s := by
      have hz' := ho i j hij
      simp only [←div_pow] at hz'
      let E := Fintype.equivFinOfCardEq
        (show Fintype.card (Fin (r^e) × Fin s) = r^e*s by simp)
      exact primary_length hp hpow (fun i => F (E.symm i))
        ((Equiv.sum_comp E.symm fun t => (ξ^A i / ξ^A j)^F t).trans hz')
    rcases hp.dvd_mul.mp hdiv with h | h
    · exact (hp.coprime_iff_not_dvd.mp
        ((Nat.coprime_primes hp hr).mpr hpr)) (hp.dvd_of_dvd_pow h)
    · exact hp.coprime_iff_not_dvd.mp hsp.symm h
  have hconst := force_colour hp hr hs hsp hsr hn hz he B (hf' _) A hA hh
    (hsep x y hne hc) hc
  have hag (i j) := (hconst i).symm.trans (hconst j)
  have hrow : rows (ξ^s) (fun i => A i / s) B :=
    fun i j hij => slice_zero (hz.ne_zero hn.ne') B (hh i j (hsep i j hij (hag i j))) (hag i j)
  have hpos := Nat.mul_pos (pow_pos hp.pos u) (pow_pos hr.pos (a+e))
  have hb (i) : A i / s < p^u*r^(a+e) :=
    (Nat.div_lt_iff_lt_mul hs.pos).mpr (he ▸ hA i)
  have hs' := local_prime_capacity hp hr hs hps (hr.coprime_iff_not_dvd.mp hsr.symm)
    hpos (show p^u*r^(a+e) = 1*p^u*r^(a+e) by rw [one_mul])
    (Nat.coprime_one_left _) (hz.pow hn (he.trans (mul_comm ..)))
    _ B hb hrow (fun i j => by simp [Nat.mod_one])
  exact ⟨hs'.le,fun eq => (hs'.ne eq).elim⟩

#print axioms transversal_cell


/-- Label with the top r digits and the residue modulo s. -/
def transversalLabel (a e : ℕ) (hr : r.Prime) (hs : s.Prime) (g : ZMod N) :
    Fin (r^e) × Fin s :=
  (label (r^a) (r^e) (pow_pos hr.pos e) g,⟨g.val % s,Nat.mod_lt _ hs.pos⟩)

/-- All spectra of the same transversal modulo r^e*s share a common
complement independent of the lifts to the ambient group. -/
theorem transversal_tiles (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (hps : p < s) (hpr : p ≠ r) (hsr : s.Coprime r)
    (hn : 0 < N) (hz : IsPrimitiveRoot ξ N) (he : N = p^u*r^(a+e)*s)
    (F : Fin (r^e) × Fin s → ℕ) (hf : ∀ i j, F (i,j) % r^e = i.val)
    (hf' : ∀ i j, F (i,j) % s = j.val)
    (A : I → ℕ) (hA : ∀ i, A i < N) (hm : Fintype.card I = r^e*s)
    (ho : rows ξ A F) :
    Function.Bijective (fun z : I × {t : ZMod N //
      transversalLabel a e hr hs t = transversalLabel a e hr hs (0 : ZMod N)} =>
      (A z.1 : ZMod N) + z.2.val) := by
  apply tiles_of_translated_labels (fun i => (A i : ZMod N)) (transversalLabel a e hr hs)
    (transversalLabel a e hr hs (0 : ZMod N))
  intro g
  let f := fun i => label (r^a) (r^e) (pow_pos hr.pos e) (g - (A i : ZMod N))
  let z := fun i => (⟨(g - (A i : ZMod N)).val % s,Nat.mod_lt _ hs.pos⟩ : Fin s)
  apply packing_bounds f z (by rw [Fintype.card_fin,hm])
  intro w
  let S := {i // f i = w}
  let C := fun i : S => A i
  have hr' : r^a*r^e ∣ N := by
    rw [←pow_add,he]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hP (i j : S) : High r a e (C i) (C j) := by
    intro hlow
    rw [pow_add]
    exact translated_label (pow_pos hr.pos e) hr' g (i.property.trans j.property.symm) hlow
  exact transversal_cell hp hr hs hps hpr hsr hn hz he F hf hf' C
    (fun i => hA i) (fun i j h => ho _ _ (fun e => h (Subtype.ext e))) hP g

#print axioms transversal_tiles
end Fuglede.Three


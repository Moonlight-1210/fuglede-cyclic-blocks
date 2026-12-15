import FugledeThreeUniversal

/-! Mixed cardinality d r^e in a modulus H d p^u r^a. -/
namespace Fuglede.Three
open Cyclic Digits Finset
variable {N H K d r p a e u : ℕ} {ξ : ℂ} {I : Type*} [Fintype I]

/-- Removing odd coprime factors does not require changing any
representatives in the displayed character sums. -/
theorem odd_keep_rows {m : ℕ} (hn : 0 < N) (he : N = H*K)
    (ho : Odd H) (hc : H.Coprime K) (hcm : H.Coprime m) (hm : 0 < m)
    (F : Fin m → ℕ) (A : I → ℕ) (hA : ∀ i, A i < N)
    (hsize : Fintype.card I = m) (hs : rows (standard N) A F) :
    rows (standard K) A F := by
  classical
  have hk : 0 < K := Nat.pos_of_ne_zero (by intro e; simp [he,e] at hn)
  have hξ : IsPrimitiveRoot (standard K) K := Complex.isPrimitiveRoot_exp _ hk.ne'
  let J := Fintype.equivFinOfCardEq hsize
  have hrow : rows (standard N) (fun i => A (J.symm i)) F :=
    fun i k hi => hs _ _ (fun h => hi (J.symm.injective h))
  have hcard : H.Coprime (Fintype.card (Fin m)) := by simpa only [Fintype.card_fin] using hcm
  have hpj := odd_project hn he ho hc hcard (fun i => hA (J.symm i)) hrow
    (by rw [Fintype.card_fin]; exact hm.ne')
  intro i j hij
  have hx := hpj (J i) (J j) (fun h => hij (J.injective h))
  have eq (v y : ℕ) :
      ((standard K)^v)^y = ((standard K)^(v%K))^(y%K) := by
    rw [pow_eq_pow_mod v hξ.pow_eq_one]
    apply pow_eq_pow_mod
    rw [←pow_mul,mul_comm,pow_mul,hξ.pow_eq_one,one_pow]
  simp only [Equiv.symm_apply_apply] at hx
  refine Eq.trans (Fintype.sum_congr _ _ ?_) hx
  intro y
  rw [eq (A i) (F y),eq (A j) (F y)]

/-- Inside one d-class cancel the representative and rescale the
frequency. The other coordinates retain their first differing digit. -/
theorem slice_zero {Y : Type*} [Fintype Y] {x y : ℕ}
    (hz : ξ ≠ 0) (F : Y → ℕ) (h : ZeroPair ξ F x y) (hd : x % d = y % d) :
    ZeroPair (ξ^d) F (x/d) (y/d) := by
  have he (z) : ξ^z = (ξ^d)^(z/d)*ξ^(z%d) := by
    rw [←pow_mul,←pow_add,add_comm,Nat.mod_add_div]
  simp only [ZeroPair,← div_pow] at h ⊢
  rw [he x,he y,hd, mul_div_mul_right _ _ (pow_ne_zero _ hz)] at h
  exact h

theorem slice_eq {x y : ℕ} (hd : x % d = y % d) (hc : d.Coprime r) (s : ℕ) :
    (x/d) % r^s = (y/d) % r^s ↔ x % r^s = y % r^s := by
  change x/d ≡ y/d [MOD r^s] ↔ x ≡ y [MOD r^s]
  constructor
  · intro h
    have h' := (h.mul_left d).add_left (x%d)
    rw [Nat.mod_add_div,hd,Nat.mod_add_div] at h'
    exact h'
  · intro h
    apply Nat.ModEq.cancel_left_of_coprime (hc.pow_right s).symm
    apply Nat.ModEq.add_left_cancel' (x%d)
    rw [Nat.mod_add_div,hd,Nat.mod_add_div]
    exact h

variable [NeZero N]

noncomputable def mixedLabel (p a : ℕ) (hr : r.Prime) (hd : 0 < d)
    (F : Fin (d*r^e) → ℕ) (g : ZMod N) :
    Fin d × (↥(Good F p a r) → Fin r) :=
  (⟨g.val%d,Nat.mod_lt _ hd⟩,fun k => label (r^(a-1-k.val)) r hr.pos g)

omit [Fintype I] in
/-- All translates inject into d labels times a single set of opposite
digits computed from F. -/
theorem mixed_injective (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hd : 0 < d) (hdr : d.Coprime r) (hpd : p.Coprime d)
    (he : N = H*(d*(p^u*r^a)))
    (F : Fin (d*r^e) → ℕ) (A : I → ℕ)
    (hs : rows (standard (d*(p^u*r^a))) A F) (g : ZMod N) :
    Function.Injective (fun i => mixedLabel p a hr hd F (g - (A i : ZMod N))) := by
  let T := p^u*r^a
  have ht : 0 < T := Nat.mul_pos (pow_pos hp.pos u) (pow_pos hr.pos a)
  let z := standard (d*T)
  have hz : IsPrimitiveRoot z (d*T) :=
    Complex.isPrimitiveRoot_exp _ (Nat.mul_pos hd ht).ne'
  have hw : IsPrimitiveRoot (z^d) T := hz.pow (Nat.mul_pos hd ht) rfl
  have hdm : ¬p ∣ d*r^e := hp.coprime_iff_not_dvd.mp
    (hpd.mul_right (((Nat.coprime_primes hp hr).mpr hpr).pow_right e))
  have hdN : d ∣ N := by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  intro i j hij
  by_contra hne
  have hdeq := (translated_residue hdN g).mp
    (show (g-(A i : ZMod N)).val % d = (g-(A j : ZMod N)).val % d from
      congrArg Fin.val (congrArg Prod.fst hij))
  have hzero := slice_zero (hz.ne_zero (Nat.mul_pos hd ht).ne') F (hs i j hne) hdeq
  have hfull : A i % r^a ≠ A j % r^a := by
    intro h
    have hu := (diff_unity ht hw (pow_pos hr.pos a) rfl _ _).mpr
      ((slice_eq hdeq hdr a).mpr h)
    exact hdm (primary_length hp hu F (by simpa only [ZeroPair,div_pow] using hzero))
  obtain ⟨s,hs₀,hs₁,hs₂⟩ := split_point hfull
  let k := a-1-s
  have hka : a = s+(k+1) := by unfold k; omega
  have hks : a-1-k = s := by unfold k; omega
  have hsg : k ∈ Good F p a r :=
    mem_good (by omega) (forced_layer hp hr hpr ht rfl hw F hzero hka
      ((slice_eq hdeq hdr s).mpr hs₁) (mt (slice_eq hdeq hdr (s+1)).mp hs₂))
  have hlabel := congrFun (congrArg Prod.snd hij) ⟨k,hsg⟩
  change label (r^(a-1-k)) r hr.pos (g - (A i : ZMod N)) =
    label (r^(a-1-k)) r hr.pos (g - (A j : ZMod N)) at hlabel
  rw [hks] at hlabel
  have hdiv : r^s*r ∣ N := by
    rw [←pow_succ,he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (pow_dvd_pow r hs₀) _) _) _
  apply hs₂
  rw [pow_succ]
  exact translated_label hr.pos hdiv g hlabel hs₁

#print axioms mixed_injective



/-- The only size test required is the count of all modularly balanced
r-levels. This count uses only F. -/
theorem mixed_common (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hd : 0 < d) (hdr : d.Coprime r) (hpd : p.Coprime d)
    (he : N = H*(d*(p^u*r^a))) (ho : Odd H)
    (hc : H.Coprime (d*(p^u*r^a))) (hm : H.Coprime (d*r^e))
    (F : Fin (d*r^e) → ℕ) (htest : (Good F p a r).card ≤ e)
    (A : I → ℕ) (hA : ∀ i, A i < N)
    (ha : Fintype.card I = d*r^e) (hs : rows (standard N) A F) :
    Tiles (fun i => (A i : ZMod N))
      {g | mixedLabel p a hr hd F g = mixedLabel p a hr hd F (0 : ZMod N)} := by
  classical
  have hrow := odd_keep_rows (NeZero.pos N) he ho hc hm
    (Nat.mul_pos hd (pow_pos hr.pos e)) F A hA ha hs
  intro g
  have hi := mixed_injective hp hr hpr hd hdr hpd he F A hrow g
  have hbij : Function.Bijective (fun i => mixedLabel p a hr hd F (g - (A i : ZMod N))) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨hi,Nat.le_antisymm (Fintype.card_le_of_injective _ hi) ?_⟩
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_coe,ha]
    exact Nat.mul_le_mul_left d (Nat.pow_le_pow_right hr.pos htest)
  obtain ⟨i,hi⟩ := hbij.2 (mixedLabel p a hr hd F (0 : ZMod N))
  exact ⟨i,hi,fun j hj => hbij.1 (Eq.trans hj hi.symm)⟩

theorem small_saturated_test (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hpd : p.Coprime d) (hd : d < r) (F : Fin (d*r^e) → ℕ) :
    (Good F p a r).card ≤ e := by
  have hn : ¬p ∣ Fintype.card (Fin (d*r^e)) := by
    rw [Fintype.card_fin]
    exact hp.coprime_iff_not_dvd.mp
      (hpd.mul_right (((Nat.coprime_primes hp hr).mpr hpr).pow_right e))
  have hle := good_bound (a:=a) hr F hn
  rw [Fintype.card_fin] at hle
  by_contra! h
  have hge := Nat.pow_le_pow_right hr.pos (show e+1 ≤ (Good F p a r).card from h)
  rw [pow_succ'] at hge
  exact (Nat.mul_lt_mul_of_pos_right hd (pow_pos hr.pos e)).not_ge (hge.trans hle)

/-- Mixed cardinality below the next r power. The exponent of the
unused p-coordinate can be arbitrarily large. -/
theorem mixed_small (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hd : 0 < d) (hlt : d < r) (hpd : p.Coprime d)
    (he : N = H*(d*(p^u*r^a))) (ho : Odd H)
    (hc : H.Coprime (d*(p^u*r^a))) (hm : H.Coprime (d*r^e))
    (F : Fin (d*r^e) → ℕ) (A : I → ℕ) (hA : ∀ i, A i < N)
    (ha : Fintype.card I = d*r^e) (hs : rows (standard N) A F) :
    Function.Bijective
      (fun z : I × {g : ZMod N // mixedLabel p a hr hd F g =
          mixedLabel p a hr hd F (0 : ZMod N)} => (A z.1 : ZMod N) + z.2.val) := by
  have hdr := (hr.coprime_iff_not_dvd.mpr
    (fun h => hlt.not_ge (Nat.le_of_dvd hd h))).symm
  exact (tiles_iff_bijective _ _).mp (mixed_common hp hr hpr hd hdr hpd he ho hc hm
    F (small_saturated_test hp hr hpr hpd hlt F) A hA ha hs)

#print axioms mixed_common
#print axioms mixed_small
end Fuglede.Three

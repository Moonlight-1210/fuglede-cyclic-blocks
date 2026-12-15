import FugledeThreeBridge

/-! A family of translated rectangular layers, from actual cyclic sums. -/

open Finset Fuglede.Cyclic
namespace Fuglede.Three

variable {X : Type*} [Fintype X]
variable {p q r h k l t c N D E m : ℕ} {ξ : ℂ}

theorem scalar_inj (hn : 0 < N) (hz : IsPrimitiveRoot ξ N) (x y : ℕ) :
    ξ^x = ξ^y ↔ x % N = y % N := by
  rw [pow_eq_pow_mod x hz.pow_eq_one,pow_eq_pow_mod y hz.pow_eq_one]
  exact ⟨hz.pow_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn),congrArg _⟩

/-- A high or trivial frequency cannot annihilate a standard interval
of lower words. -/
theorem interval_nonzero (hp : p.Prime) (hn : 0 < N)
    (hz : IsPrimitiveRoot ξ N) (he : N = D*p^(h+l)) {x y : ℕ}
    (hi : High p h l x y) :
    (∑ i : Fin (p^l), ((ξ^x / ξ^y)^D)^i.val) ≠ 0 := by
  intro hsum
  let z := ξ^x / ξ^y
  have hz0 : ξ ≠ 0 := hz.ne_zero hn.ne'
  have hpow (d : ℕ) : z^d = 1 ↔ (ξ^d)^x = (ξ^d)^y := by
    unfold z
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ hz0)),
      ←pow_mul,←pow_mul,←pow_mul,←pow_mul,mul_comm x d,mul_comm y d]
  have h1 : (z^D)^(p^l) = 1 := by
    have h0 : (∑ i ∈ range (p^l), (z^D)^i) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact hsum
    apply sub_eq_zero.mp
    rw [← geom_sum_mul,h0,zero_mul]
  rw [←pow_mul,hpow] at h1
  have ht : N = D*p^l*p^h := by rw [he,pow_add]; ring
  have hm := (scalar_inj (pow_pos hp.pos h) (hz.pow hn ht) x y).mp h1
  have hu := (hpow D).mpr
    ((scalar_inj (pow_pos hp.pos (h+l)) (hz.pow hn he) x y).mpr (hi hm))
  change (∑ i : Fin (p^l), (z^D)^i.val) = 0 at hsum
  simp [hu,hp.ne_zero] at hsum

/-- The two independent intervals and the list of centres. -/
def layerList (D E P Q : ℕ) (F : Fin r → ℕ) (b : Fin P × Fin Q × Fin r) : ℕ :=
  D*b.1.val + E*b.2.1.val + F b.2.2

theorem layer_factor (D E P Q : ℕ) (F : Fin r → ℕ) (z : ℂ) :
    (∑ b, z^(layerList D E P Q F b)) =
      (∑ i : Fin P, (z^D)^i.val) * ((∑ j : Fin Q, (z^E)^j.val) * ∑ w, z^(F w)) := by
  simp only [Fintype.sum_prod_type,layerList,pow_add,pow_mul,mul_assoc,
    ← Finset.mul_sum]
  simp only [← Finset.sum_mul]

omit [Fintype X] in
theorem layer_rows (hp : p.Prime) (hq : q.Prime) (hn : 0 < N)
    (hz : IsPrimitiveRoot ξ N) (he : N = D*p^(h+l)) (he' : N = E*q^(k+t))
    (A : X → ℕ) (F : Fin r → ℕ)
    (hs : rows ξ A (layerList D E (p^l) (q^t) F))
    (hP : ∀ i j, High p h l (A i) (A j))
    (hQ : ∀ i j, High q k t (A i) (A j)) : rows ξ A F := by
  intro i j hij
  have hh := hs i j hij
  simp only [←div_pow] at hh ⊢
  rw [layer_factor] at hh
  have hu := (mul_eq_zero.mp hh).resolve_left (interval_nonzero hp hn hz he (hP i j))
  exact (mul_eq_zero.mp hu).resolve_left (interval_nonzero hq hn hz he' (hQ i j))

#print axioms layer_rows




theorem diff_unity (hn : 0 < N) (hz : IsPrimitiveRoot ξ N)
    {m d : ℕ} (hm : 0 < m) (he : N = d*m) (x y : ℕ) :
    (ξ^x / ξ^y)^d = 1 ↔ x % m = y % m := by
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ (hz.ne_zero hn.ne'))),
    ←pow_mul,←pow_mul,mul_comm x d,mul_comm y d,pow_mul,pow_mul ξ d y]
  exact scalar_inj hm (hz.pow hn he) x y

/-- For N = D r^(c+1), raising the ratio to r + D t moves through
all nonconstant r modes by Galois conjugation. -/
theorem galois_digit (hr : r.Prime) (hn : 0 < N)
    (hz : IsPrimitiveRoot ξ N) (he : N = D*r^(c+1)) (hd : Nat.Coprime r D)
    (F : Fin r → ℕ) (hf : ∀ i, F i % r = i.val)
    {x y : ℕ} (hy : y < N) (hc : x % r^c = y % r^c)
    (hc' : x % r^(c+1) ≠ y % r^(c+1))
    (hs : ZeroPair ξ F x y) :
    ∀ i j, ((ξ^x / ξ^y)^F i)^r = ((ξ^x / ξ^y)^F j)^r := by
  let z := ξ^x / ξ^y
  let ρ := z^D
  have hp : ρ^r = 1 := by
    unfold ρ z
    rw [← pow_mul]
    exact (diff_unity hn hz (pow_pos hr.pos c)
      (by rw [he,pow_succ]; ring : N = D*r*r^c) _ _).mpr hc
  have hρ : IsPrimitiveRoot ρ r := by
    rw [IsPrimitiveRoot.iff_orderOf]
    rcases (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hp) with ho|ho
    · have h₁ := pow_orderOf_eq_one ρ
      rw [ho,pow_one] at h₁
      exact (hc' ((diff_unity hn hz (pow_pos hr.pos _) he _ _).mp h₁)).elim
    · exact ho
  let a := x+N-y
  have ha : a ≠ 0 := by unfold a; omega
  have ha' : z = ξ^a := by
    apply (div_eq_iff (pow_ne_zero _ (hz.ne_zero hn.ne'))).mpr
    rw [←pow_add,show a+y=x+N by unfold a; omega,pow_add,hz.pow_eq_one,mul_one]
  have h0 : ∑ i, (ξ^a)^F i = 0 := by
    rw [←ha']
    simpa only [ZeroPair,z,div_pow] using hs
  refine digit_constant hr.pos hρ (fun i => (z^F i)^r) ?_
  intro t ht ht0
  have ht' : r.Coprime t := hr.coprime_iff_not_dvd.mpr
    (fun h => ht.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) h))
  have hg : (r+D*t).Coprime N := by
    rw [he]
    apply Nat.Coprime.mul_right
    · rw [mul_comm D t,Nat.coprime_add_mul_right_left]
      exact hd
    · apply Nat.Coprime.pow_right
      rw [add_comm,Nat.coprime_add_self_left]
      exact (hd.mul_right ht').symm
  have hgg : N.gcd (a*(r+D*t)) = N.gcd a := by
    rw [Nat.gcd_comm,hg.gcd_mul_right_cancel,Nat.gcd_comm]
  have hs' := transport hn hz F ha (Nat.mul_ne_zero ha
    (Nat.ne_of_gt (Nat.add_pos_left hr.pos _))) hgg h0
  rw [pow_mul,←ha'] at hs'
  refine Eq.trans (Fintype.sum_congr _ _ ?_) hs'
  intro i
  have htρ : (ρ^t)^r = 1 := by rw [←pow_mul,mul_comm,pow_mul,hp,one_pow]
  rw [← hf i,← pow_eq_pow_mod (F i) htρ,pow_add,pow_mul z D,mul_pow,
    ← pow_mul z (F i),mul_comm (F i) r,pow_mul]
#print axioms galois_digit



/-- Simultaneous cancellation at two distinct rows against a third
would make the quotient a constant, which cannot have zero sum. -/
theorem prohibit_repeat (hr : r.Prime) (hn : 0 < N)
    (hz : IsPrimitiveRoot ξ N) (he : N = D*r^(c+1)) (hd : Nat.Coprime r D)
    (F : Fin r → ℕ) (hf : ∀ i, F i % r = i.val)
    {x y z : ℕ} (hz' : z < N) (hxy : x % r^(c+1) = y % r^(c+1))
    (hxc : x % r^c = z % r^c) (hyc : y % r^c = z % r^c)
    (hxz : x % r^(c+1) ≠ z % r^(c+1))
    (h1 : ZeroPair ξ F x z) (h2 : ZeroPair ξ F y z) (h3 : ZeroPair ξ F x y) : False := by
  have hh := galois_digit hr hn hz he hd F hf hz' hxc hxz h1
  have hh' := galois_digit hr hn hz he hd F hf hz' hyc (hxy ▸ hxz) h2
  let w := ξ^x / ξ^y
  have nw : w ≠ 0 := div_ne_zero (pow_ne_zero _ (hz.ne_zero hn.ne'))
    (pow_ne_zero _ (hz.ne_zero hn.ne'))
  have hw : w^D = 1 := (diff_unity hn hz (pow_pos hr.pos _) he x y).mpr hxy
  have ht (i j : Fin r) : w^F i = w^F j := by
    let v := w^F i / w^F j
    have hv : v^D = 1 := by
      unfold v
      rw [div_pow,←pow_mul,←pow_mul,mul_comm (F i),mul_comm (F j),
        pow_mul,pow_mul w D,hw,one_pow,one_pow,div_one]
    have hv' : v^r = 1 := by
      unfold v
      rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ nw))]
      have hwe : w = (ξ^x / ξ^z) / (ξ^y / ξ^z) := by
        rw [div_div_div_cancel_right₀ (pow_ne_zero _ (hz.ne_zero hn.ne'))]
      rw [hwe,div_pow,div_pow (ξ^x/ξ^z),div_pow _ _ r,div_pow _ _ r,hh i j,hh' i j]
    have hvo := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hv') (orderOf_dvd_of_pow_eq_one hv)
    have hone := pow_orderOf_eq_one v
    rw [hd.gcd_eq_one] at hvo
    rw [Nat.eq_one_of_dvd_one hvo,pow_one] at hone
    exact (div_eq_one_iff_eq (pow_ne_zero _ nw)).mp hone
  let i : Fin r := ⟨0,hr.pos⟩
  have hzero : ∑ j, w^F j = 0 := by simpa only [w,div_pow,ZeroPair] using h3
  have hc : (∑ j, w^F j) = ∑ _ : Fin r, w^F i :=
    Fintype.sum_congr _ _ (fun j => ht j i)
  rw [hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hzero
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hr.ne_zero) (pow_ne_zero _ nw)) hzero

#print axioms prohibit_repeat



/-- A column transversal modulo r has no two orthogonal rows with
distinct residues modulo r^c. This does not assume a square matrix. -/
theorem centre_agree (hr : r.Prime) (hn : 0 < N)
    (hz : IsPrimitiveRoot ξ N) (he : N = D*r^(c+1))
    (F : Fin r → ℕ) (hf : ∀ i, F i % r = i.val)
    (A : X → ℕ) (hA : ∀ i, A i < N) (hs : rows ξ A F) :
    ∀ i j, A i % r^c = A j % r^c := by
  classical
  intro i j
  by_contra h
  have hd : N = D*r^c*r^1 := by rw [he,pow_succ,pow_one,mul_assoc]
  have hc := opposite_sum hn hz hA hs hr hd (dvd_mul_left _ D) h 0
  let z : Fin r := ⟨0,hr.pos⟩
  have ht : fibre F (r^1) 0 = {z} := by
    ext y
    simp only [fibre,mem_filter,mem_univ,true_and,pow_one,hf,Nat.zero_mod,
      mem_singleton,Fin.ext_iff]
    rfl
  have nx : (Fintype.card X:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  rw [ht,sum_singleton] at hc
  simp [fourier,back,hz.ne_zero hn.ne',nx] at hc

variable [NeZero N]

theorem centre_capacity (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpr : p < r) (hqr : ¬q ∣ r)
    (hn : 0 < N) (hz : IsPrimitiveRoot ξ N) (he : N = r^(c+1)*p^h*q^k)
    (F : Fin r → ℕ) (hf : ∀ i, F i % r = i.val)
    (A : X → ℕ) (hA : ∀ i, A i < N) (hs : rows ξ A F) (g : ZMod N) :
    Fintype.card X ≤ r ∧ (Fintype.card X = r →
      Function.Injective (fun i => label (r^c) r hr.pos (g - (A i:ZMod N)))) := by
  by_cases ht : Function.Injective (fun i => label (r^c) r hr.pos (g - (A i:ZMod N)))
  · exact ⟨(Fintype.card_le_of_injective _ ht).trans_eq (Fintype.card_fin _),fun _ => ht⟩
  unfold Function.Injective at ht
  push Not at ht
  obtain ⟨i,j,hL,hne⟩ := ht
  have he' : N = p^h*q^k*r^(c+1) := by rw [he]; ring
  have hd : r.Coprime (p^h*q^k) :=
    (((Nat.coprime_primes hr hp).mpr hpr.ne.symm).pow_right _).mul_right
      ((hq.coprime_iff_not_dvd.mpr hqr).symm.pow_right _)
  have hc := centre_agree hr hn hz he' F hf A hA hs
  have hdiv : r^c*r ∣ N := by rw [←pow_succ,he']; exact dvd_mul_left ..
  have heq := translated_label hr.pos hdiv g hL (hc i j)
  rw [←pow_succ] at heq
  have hconst (w) : A i % r^(c+1) = A w % r^(c+1) := by
    by_contra hx
    have hiw : i ≠ w := fun h => hx (by rw [h])
    have hjw : j ≠ w := fun h => hx (by rw [← h]; exact heq)
    exact prohibit_repeat hr hn hz he' hd F hf (hA w) heq (hc i w) (hc j w) hx
      (hs i w hiw) (hs j w hjw) (hs i j hne)
  have hsmall := local_prime_capacity hp hq hr hpr hqr hn he
    (((Nat.coprime_primes hr hp).mpr hpr.ne.symm).pow_left _)
    hz A F hA hs (fun x y => (hconst x).symm.trans (hconst y))
  exact ⟨hsmall.le,fun eq => (hsmall.ne eq).elim⟩

#print axioms centre_capacity


/-- A common complement for all spectra of a union of translated
rectangles. No Fourier zero tests are assumed. The centres only need
to run through the r residues. Neither semigroup exclusions nor a
digit spacing bound are needed. -/
theorem translated_layers
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpr : p < r) (hqr : ¬q ∣ r)
    (hn : 0 < N) (he : N = r^(c+1)*p^(h+l)*q^(k+t)) (hz : IsPrimitiveRoot ξ N)
    (hD : N = D*p^(h+l)) (hE : N = E*q^(k+t))
    (F : Fin r → ℕ) (hf : ∀ i, F i % r = i.val)
    (A : X → ℕ) (hA : ∀ i, A i < N) (hm : Fintype.card X = p^l*q^t*r)
    (hs : rows ξ A (layerList D E (p^l) (q^t) F)) :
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
  have hs' : rows ξ C (layerList D E (p^l) (q^t) F) :=
    fun i j h => hs i j (fun e => h (Subtype.ext e))
  have hp' : p^h*p^l ∣ N := by rw [←pow_add,hD]; exact dvd_mul_left ..
  have hq' : q^k*q^t ∣ N := by rw [←pow_add,hE]; exact dvd_mul_left ..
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
  have hu := layer_rows hp hq hn hz hD hE C F hs' hP hQ
  exact centre_capacity hp hq hr hpr hqr hn hz he F hf C (fun i => hA i) hu g

#print axioms translated_layers

end Fuglede.Three

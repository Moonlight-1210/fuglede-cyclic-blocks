import FugledeThreeParity
import FugledeWidthTree
import Mathlib.Data.Fintype.Pi

/-! The centres have prime-power cardinality. No residue transversal
or shape is required. -/
namespace Fuglede.Three
open Cyclic Digits

variable {X : Type*} [Fintype X]
variable {N H K r e a p u : ℕ} [NeZero N]

/-- A position in the column tree selects its opposite row digit. -/
noncomputable def freeLabel (p a : ℕ) (hr : r.Prime) (F : Fin (r^e) → ℕ)
    (g : ZMod N) : ↥(Good F p a r) → Fin r :=
  fun k => label (r^(a-1-k.val)) r hr.pos g

omit [Fintype X] in
/-- A full-size list after deletion of the odd coprime part cannot
split at an unselected digit. This statement holds for every translate. -/
theorem free_injective (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (_hn : 0 < N) (he : N = H * (p^u * r^a))
    (F : Fin (r^e) → ℕ) (A : X → ℕ)
    (hs : rows (standard (p^u * r^a)) (fun i => A i % (p^u * r^a)) F)
    (g : ZMod N) :
    Function.Injective (fun i => freeLabel p a hr F (g - (A i : ZMod N))) := by
  let K := p^u*r^a
  have hk : 0 < K := Nat.mul_pos (pow_pos hp.pos u) (pow_pos hr.pos a)
  have hξ : IsPrimitiveRoot (standard K) K := Complex.isPrimitiveRoot_exp _ hk.ne'
  have hm := hp.coprime_iff_not_dvd.mp (((Nat.coprime_primes hp hr).mpr hpr).pow_right e)
  have hi := other_prime_injective hp hm hk rfl hr hξ _ _ hs
  intro i j hij
  by_contra hne
  have hd : A i % r^a ≠ A j % r^a := by
    intro h
    apply hne
    apply hi
    simpa only [Nat.mod_mod_of_dvd _ (dvd_mul_left (r^a) (p^u))] using h
  obtain ⟨s,hs₀,hs₁,hs₂⟩ := split_point hd
  let k := a-1-s
  have hka : a = s+(k+1) := by unfold k; omega
  have hks : a-1-k = s := by unfold k; omega
  have hsd : r^s ∣ K := dvd_trans (pow_dvd_pow r hs₀.le) (dvd_mul_left ..)
  have hsd' : r^(s+1) ∣ K := dvd_trans (pow_dvd_pow r hs₀) (dvd_mul_left ..)
  have hsg : k ∈ Good F p a r := by
    apply mem_good (by omega)
    apply forced_layer hp hr hpr hk (show K = p^u*r^a from rfl) hξ
      (x := A i % K) (y := A j % K) F (hs i j hne) hka
    · simpa only [Nat.mod_mod_of_dvd _ hsd] using hs₁
    · simpa only [Nat.mod_mod_of_dvd _ hsd'] using hs₂
  have hlabel := congrFun hij ⟨k,hsg⟩
  change label (r^(a-1-k)) r hr.pos (g - (A i : ZMod N)) =
    label (r^(a-1-k)) r hr.pos (g - (A j : ZMod N)) at hlabel
  rw [hks] at hlabel
  have hdiv : r^s*r ∣ N := by rw [←pow_succ,he]; exact dvd_mul_of_dvd_right hsd' _
  apply hs₂
  rw [pow_succ]
  exact translated_label hr.pos hdiv g hlabel hs₁

theorem free_capacity (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hn : 0 < N) (he : N = H * (p^u * r^a))
    (ho : Odd H) (hc : H.Coprime (p^u * r^a)) (hle : e ≤ a)
    (F : Fin (r^e) → ℕ) (A : X → ℕ) (hA : ∀ i, A i < N)
    (hs : rows (standard N) A F) (g : ZMod N) :
    Fintype.card X ≤ r^e ∧ (Fintype.card X = r^e →
      Function.Bijective (fun i => freeLabel p a hr F (g - (A i : ZMod N)))) := by
  classical
  have hz : IsPrimitiveRoot (standard N) N := Complex.isPrimitiveRoot_exp _ hn.ne'
  refine ⟨row_bound (pow_pos hr.pos e) hn hz F A hs,?_⟩
  intro hsize
  have hdiv := dvd_trans (pow_dvd_pow r hle) (dvd_mul_left (r^a) (p^u))
  have hpj := projected_centres hn he ho hc hsize hr hdiv A hA F hs
  have hi := free_injective hp hr hpr hn he F A hpj g
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨hi,Nat.le_antisymm (Fintype.card_le_of_injective _ hi) ?_⟩
  have hnm : ¬ p ∣ Fintype.card (Fin (r^e)) := by
    rw [Fintype.card_fin]
    exact hp.coprime_iff_not_dvd.mp (((Nat.coprime_primes hp hr).mpr hpr).pow_right e)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hsize]
  simpa only [Fintype.card_fin] using good_bound (a:=a) hr F hnm

#print axioms free_injective
#print axioms free_capacity
end Fuglede.Three



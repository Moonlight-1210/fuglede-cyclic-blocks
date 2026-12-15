import FugledeBlocksParent
import FugledeEdge
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The cross-entry condition from a cyclic spectral pair

We use the native cyclic pairing. At the cut h,l the column children
are labelled by v + p^l w j. This harmless permutation makes the mask
the Fourier matrix of the primitive p-th root η.
-/

open Matrix Finset Fuglede.Cyclic
namespace Fuglede.Blocks
noncomputable section

variable {p h l N w : ℕ} {ζ η : ℂ}

theorem phase_root (hn : 0 < N) (hz : IsPrimitiveRoot ζ N) (a : ℕ) :
    ζ^a * star (ζ^a) = 1 := by
  change ζ^a * (starRingEnd ℂ) (ζ^a) = 1
  rw [RCLike.mul_conj, norm_pow, hz.norm'_eq_one hn.ne', one_pow]
  simp

def fourierMask (η : ℂ) (i j : Fin p) := η^(i.val * j.val)

theorem mask_hadamard (hp : 0 < p) (he : IsPrimitiveRoot η p) :
    Hadamard (fourierMask (p := p) η) where
  phase := fun _ _ => phase_root hp he _
  rows := by
    intro i t hit
    have hn : η^t.val ≠ 0 := pow_ne_zero _ (he.ne_zero hp.ne')
    have hd : η^i.val / η^t.val ≠ 1 := by
      intro hx
      exact hit (Fin.ext (he.pow_inj i.isLt t.isLt ((div_eq_one_iff_eq hn).mp hx)))
    have hstar (a : ℕ) : star (η^a) = (η^a)⁻¹ :=
      eq_inv_of_mul_eq_one_right (phase_root hp he _)
    have hh (i : Fin p) : (η^i.val)^p = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, he.pow_eq_one, one_pow]
    simp only [fourierMask, hstar, ← div_eq_mul_inv]
    simp only [pow_mul, ← div_pow]
    rw [Fin.sum_univ_eq_sum_range (fun j => (η^i.val / η^t.val)^j), geom_sum_eq hd,
      div_pow, hh, hh]
    simp

theorem step_difference (hp : 0 < p) (hn : p^(h+1) ∣ N) {u x y : ℕ}
    (hy : y < N) {i t : Fin p} (hit : i ≠ t)
    (hx : x % p^(h+1) = (u + p^h * i.val) % p^(h+1))
    (ht : y % p^(h+1) = (u + p^h * t.val) % p^(h+1)) :
    ∃ d, x + N = p^h * d + y ∧ ¬ p ∣ d ∧ d + t.val ≡ i.val [MOD p] := by
  let c := x + N - y
  have hc : c + y = x + N := Nat.sub_add_cancel (by omega)
  have hX : x + N ≡ u + p^h * i.val [MOD p^(h+1)] := by
    have he := (Nat.modEq_zero_iff_dvd.mpr hn).add_left x
    rw [add_zero] at he
    exact he.trans hx
  have ht' : c + (u + p^h * t.val) ≡ u + p^h * i.val [MOD p^(h+1)] := by
    rw [← hc] at hX
    exact (Nat.ModEq.add_left c (Nat.ModEq.symm ht)).trans hX
  rw [add_left_comm, pow_succ] at ht'
  have hd := Nat.ModEq.add_left_cancel' u ht'
  have hc' : p^h ∣ c := by
    have hh := hd.of_mul_right p
    rw [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.mul_mod_right] at hh
    exact Nat.dvd_of_mod_eq_zero hh
  obtain ⟨d,hd'⟩ := hc'
  rw [hd', ← mul_add] at hd
  have hd0 := Nat.ModEq.mul_left_cancel' (pow_ne_zero h hp.ne') hd
  refine ⟨d, by rw [← hc, hd'], ?_, hd0⟩
  intro ha
  have ht0 := (Nat.modEq_zero_iff_dvd.mpr ha).add_right t.val
  rw [zero_add] at ht0
  exact hit (Fin.ext ((hd0.symm.trans ht0).eq_of_lt_of_lt i.isLt t.isLt))

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {A B : X → ℕ}

def axis (A : X → ℕ) (d u : ℕ) : Matrix X X ℂ :=
  diagonal fun x => if A x % d = u % d then 1 else 0

def dualAxis (ζ : ℂ) (A B : X → ℕ) (d v : ℕ) : Matrix X X ℂ :=
  fourier ζ A B * axis B d v * back ζ A B

def rowKids (p h u : ℕ) (A : X → ℕ) (i : Fin p) :=
  axis A (p^(h+1)) (u + p^h * i.val)

def colKids (p l w v : ℕ) (ζ : ℂ) (A B : X → ℕ) (j : Fin p) :=
  dualAxis ζ A B (p^(l+1)) (v + p^l * (w*j.val))

def edgeRoot (p h l w : ℕ) (ζ : ℂ) := (ζ^(p^h*w))^(p^l)

theorem dual_entry (ζ : ℂ) (A B : X → ℕ) (d v : ℕ) (x y : X) :
    dualAxis ζ A B d v x y =
      ∑ z ∈ fibre B d v, fourier ζ A B x z * back ζ A B z y := by
  rw [dualAxis, axis, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, fibre, sum_filter]

theorem cyclic_common (hp : p.Prime) (hn : 0 < N) (hz : IsPrimitiveRoot ζ N)
    (hw : N = p^h*w*p^(l+1)) (hA : ∀ i, A i < N) (hr : rows ζ A B)
    (u v : ℕ) :
    Common (rowKids p h u A) (colKids p l w v ζ A B) (fourierMask (edgeRoot p h l w ζ)) := by
  intro i t hit j k
  ext x y
  simp only [Matrix.smul_apply, rowKids, axis, Matrix.mul_diagonal, Matrix.diagonal_mul,
    smul_eq_mul]
  split
  next hx =>
    split
    next ht =>
      have hpN : p^(h+1) ∣ N := by
        rw [hw, pow_succ, pow_succ]
        exact ⟨w*p^l, by ring⟩
      obtain ⟨d,hd,hpd,hmod⟩ := step_difference hp.pos hpN (hA y) hit hx ht
      have he (z : X) : (ζ^A x)^B z / (ζ^A y)^B z = (ζ^(p^h*d))^B z := by
        rw [← div_pow, show ζ^A x / ζ^A y = ζ^(p^h*d) from
          (div_eq_iff (pow_ne_zero _ (hz.ne_zero hn.ne'))).mpr (by
            rw [← pow_add, ← hd, pow_add, hz.pow_eq_one, mul_one])]
      have hxy : x ≠ y := by
        intro hxy
        have hh : p^(h+1) ∣ p^h*d := by
          rw [hxy, add_comm (p^h*d)] at hd
          exact (add_left_cancel hd) ▸ hpN
        rw [pow_succ] at hh
        exact hpd (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos h) hh)
      have hh := hr x y hxy
      simp_rw [he] at hh
      let η := edgeRoot p h l w ζ
      have hη : IsPrimitiveRoot η p := (hz.pow hn hw).pow (pow_pos hp.pos _) (pow_succ _ _)
      let M := ∑ z ∈ fibre B (p^(l+1)) v, (ζ^(p^h*d))^(B z)
      have same (a : Fin p) : star (fourierMask η i a) * fourierMask η t a *
            (1 * colKids p l w v ζ A B a x y * 1) = M * (Fintype.card X : ℂ)⁻¹ := by
        rw [one_mul, mul_one, colKids, dual_entry]
        simp only [fourier, back, Matrix.of_apply, ← mul_div_assoc, ← div_eq_mul_inv, he]
        rw [← Finset.sum_div]
        have hf := edge_response hp hn hz hw B hpd hh v a.val
        rw [hf]
        have hphase : fourierMask η t a * η^(d*a.val) = fourierMask η i a := by
          unfold fourierMask
          rw [← pow_add, ← add_mul, add_comm, pow_eq_pow_mod ((d+t.val)*a.val) hη.pow_eq_one,
            pow_eq_pow_mod (i.val*a.val) hη.pow_eq_one, show (d+t.val)*a.val % p =
              i.val*a.val % p from hmod.mul_right a.val]
        change star (fourierMask η i a) * fourierMask η t a *
            (η^(d*a.val) * M / (Fintype.card X : ℂ)) = _
        rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc, mul_assoc (star _), hphase,
          mul_comm (star _), (mask_hadamard hp.pos hη).phase, one_mul, div_eq_mul_inv]
      exact (same j).trans (same k).symm
    next => simp
  next => simp

#print axioms cyclic_common

end
end Fuglede.Blocks



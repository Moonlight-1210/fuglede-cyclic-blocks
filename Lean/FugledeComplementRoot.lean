import FugledeGlobal

/-! A missing prime-power test supplies a Fourier zero of the complement. -/
open Finset
namespace Fuglede.Global
theorem digit_zero {N d p k : ℕ} {z : ℂ} (hn : 0 < N) (hd : d ∣ N)
    (hz : IsPrimitiveRoot z d) (hp : p.Prime) (he : d.factorization p = k+1) :
    ∑ i : Fin p, z^(N / p^(N.factorization p) * p^k * i.val) = 0 := by
  let w := N / p^(N.factorization p)
  let u := d / p^(d.factorization p)
  have hw : ¬p ∣ w := Nat.not_dvd_ordCompl hp hn.ne'
  have hd' := Nat.pos_of_dvd_of_pos hd hn
  have hu : u ∣ w := by
    have hu' : u ∣ N := dvd_trans (Nat.ordCompl_dvd d p) hd
    have hm : N = p^(N.factorization p) * w := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
    rw [hm] at hu'
    exact ((Nat.coprime_ordCompl hp hd'.ne').symm.pow_right _).dvd_of_dvd_mul_left hu'
  have hde : d = p^(k+1)*u := by
    rw [← he]
    exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have hne : z ^ (w*p^k) ≠ 1 := by
    intro h
    have hdiv := (hz.pow_eq_one_iff_dvd _).mp h
    have ht : p^(k+1) ∣ w*p^k := dvd_trans (by rw [hde]; exact dvd_mul_right ..) hdiv
    have h' := ((hp.coprime_iff_not_dvd.mpr hw).pow_left _).dvd_of_dvd_mul_left ht
    exact (Nat.not_succ_le_self k) ((pow_dvd_pow_iff hp.ne_zero (by simpa using hp.ne_one)).mp h')
  have hz' : (z ^ (w*p^k))^p = 1 := by
    rw [← pow_mul, mul_assoc, ← pow_succ, mul_comm w, hz.pow_eq_one_iff_dvd, hde]
    exact mul_dvd_mul_left _ hu
  change ∑ i : Fin p, z ^ (w*p^k*i.val) = 0
  simp_rw [pow_mul z (w*p^k)]
  rw [Fin.sum_univ_eq_sum_range (fun i => (z^(w*p^k))^i),geom_sum_eq hne,
    hz',sub_self,zero_div]

#print axioms digit_zero
end Fuglede.Global

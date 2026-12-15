import FugledeWidthTrial
import FugledeBinaryCRT
import FugledeFinite

/-! Compression bound in cyclic coordinates. -/
namespace Fuglede.Binary
open Fuglede.Digits Fuglede.Cyclic Fuglede.Switch

theorem trial {X : Type*} [Fintype X] (hm : Fintype.card X ≠ 0) :
    Global.Trial X (fun p => Width.cap p (Fintype.card X)) := by
  classical
  intro N p a w A B hp hn he hw hA hr W
  obtain ⟨y,b,T,L,n,_,_,ht,hsize,_,_,htest,_⟩ := Width.trials hp hn he hw hA hr hm
  obtain ⟨V,hu,hf⟩ := htest W
  obtain ⟨U,D,hle,ha,hv,hr'⟩ := crt_rows hp hw V ht hu
  exact ⟨n,hsize,V,U,D,hle,ha,hv,hr',hf⟩

theorem cap_zero {p m : ℕ} (hp : p.Prime) (h : ¬p ∣ 2*m) : Width.cap p m = 0 := by
  have hne : p ≠ 2 := fun he => h (he.symm ▸ dvd_mul_right 2 m)
  have hbig : 2 < p := by have := hp.two_le; omega
  have hnd : ¬p ∣ m := fun hd => h (dvd_mul_of_dvd_right hd _)
  simp [Width.cap,hbig,Width.massCap,Nat.factorization_eq_zero_of_not_dvd hnd]

#print axioms trial
#print axioms cap_zero
end Fuglede.Binary

import FugledeBlocksFactor
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Opposite resolutions on a common parent projection

Compression by an orthonormal frame allows a parent of any rank, including
zero. The mask path can be specified by a single identity on opposite
children. It need not be supplied with a family of unitary matrices.
-/

open Finset Matrix
namespace Fuglede.Blocks

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]

/-- Orthogonal retraction onto a projection range, including rank zero. -/
theorem frame (D : Matrix X X ℂ) (hd : D * D = D) (ha : star D = D) :
    ∃ n : ℕ, ∃ Y : Matrix X (Fin n) ℂ, Y * Yᴴ = D ∧ Yᴴ * Y = 1 := by
  let f := D.toEuclideanLin
  let b := stdOrthonormalBasis ℂ (LinearMap.range f)
  let e := EuclideanSpace.basisFun X ℂ
  let g : (LinearMap.range f) →ₗ[ℂ] EuclideanSpace ℂ X := (LinearMap.range f).subtype
  let h : EuclideanSpace ℂ X →ₗ[ℂ] (LinearMap.range f) := f.rangeRestrict
  have hf : f.comp f = f := by
    unfold f
    rw [toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, hd]
  have hgh : g.comp h = f := rfl
  have hhg : h.comp g = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    exact LinearMap.congr_fun hf x
  have hfa : LinearMap.adjoint f = f := by
    unfold f
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.star_eq_conjTranspose, ha]
  have hg : LinearMap.adjoint (𝕜 := ℂ) (E := LinearMap.range f) (F := EuclideanSpace ℂ X) g = h := by
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [LinearMap.adjoint_inner_right, Submodule.coe_inner]
    change inner ℂ (g x) y = inner ℂ (g x) (f y)
    rw [← LinearMap.adjoint_inner_left, hfa]
    have hx : f (g x) = g x := by
      exact congrArg g (LinearMap.congr_fun hhg x)
    rw [hx]
  refine ⟨Module.finrank ℂ (LinearMap.range f), LinearMap.toMatrix b.toBasis e.toBasis g, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_adjoint, hg, ← LinearMap.toMatrix_comp, hgh]
    unfold e f
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  · rw [← LinearMap.toMatrix_adjoint, hg, ← LinearMap.toMatrix_comp, hhg, LinearMap.toMatrix_id]

section
variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

structure Children (D : R) (P : I → R) : Prop where
  adj : ∀ i, star (P i) = P i
  idem : ∀ i, P i * P i = P i
  orth : ∀ i t, i ≠ t → P i * P t = 0
  total : ∑ i, P i = D

variable {D : R} {P S : I → R} {H : I → I → ℂ}

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem Children.left (a : Children D P) (i : I) : D * P i = P i := by
  rw [← a.total, sum_mul, Fintype.sum_eq_single i]
  · rw [a.idem]
  · exact fun k hk => a.orth k i hk

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem Children.right (a : Children D P) (i : I) : P i * D = P i := by
  rw [← a.total, mul_sum, Fintype.sum_eq_single i]
  · rw [a.idem]
  · exact fun k hk => a.orth i k hk.symm

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem Children.parent (a : Children D P) : D * D = D ∧ star D = D := by
  constructor
  · conv_lhs => rhs; rw [← a.total]
    rw [mul_sum]
    simp only [a.left, a.total]
  · rw [← a.total, star_sum]
    simp only [a.adj]

/-- A scalar mask on the matrix of the identity between two decompositions
of the same parent. At the reference mask H this is the parent projection. -/
def transition (P S : I → R) (H Z : I → I → ℂ) : R :=
  ∑ i, ∑ j, (Z i j * star (H i j)) • (P i * S j)

/-- Equality of the dephased mixed Gram entries across the column children. -/
def Common (P S : I → R) (H : I → I → ℂ) : Prop :=
  ∀ i t, i ≠ t → ∀ j k, (star (H i j) * H t j) • (P i * S j * P t) =
    (star (H i k) * H t k) • (P i * S k * P t)

omit [StarModule ℂ R] in
theorem transition_ref (p : Children D P) (s : Children D S) (hH : Hadamard H) :
    transition P S H H = D := by
  simp only [transition, hH.phase, one_smul, ← mul_sum, s.total, p.right, p.total]

omit [StarModule ℂ R] in
theorem support (p : Children D P) (s : Children D S) (H Z : I → I → ℂ) :
    D * transition P S H Z = transition P S H Z ∧ transition P S H Z * D = transition P S H Z := by
  constructor
  · simp only [transition, mul_sum, mul_smul_comm, ← mul_assoc, p.left]
  · simp only [transition, sum_mul, smul_mul_assoc, mul_assoc, s.right]

omit [StarModule ℂ R] in
theorem trans_corner (p : Children D P) (s : Children D S) (H Z : I → I → ℂ) (i j : I) :
    P i * transition P S H Z * S j = (Z i j * star (H i j)) • (P i * S j) := by
  rw [transition, mul_sum, Fintype.sum_eq_single i]
  · rw [mul_sum, sum_mul, Fintype.sum_eq_single j]
    · rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, p.idem, mul_assoc, s.idem]
    · intro k hk
      rw [mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, s.orth _ _ hk, mul_zero,
        mul_zero, smul_zero]
  · intro t ht
    rw [mul_sum]
    apply sum_eq_zero
    intro k _
    rw [mul_smul_comm, ← mul_assoc, p.orth _ _ ht.symm, zero_mul, smul_zero]




theorem transition_unitary (p : Children D P) (s : Children D S) (hH : Hadamard H)
    (hc : Common P S H) (σ : Equiv.Perm I) :
    let M := transition P S H (fun i j => H i (σ j))
    M * star M = D := by
  let Z := fun i j => H i (σ j)
  let M := transition P S H Z
  have hM : D * M = M ∧ M * D = M := support p s H Z
  have hM' : star M * D = star M := by
    have h := congrArg star hM.1
    rwa [star_mul, p.parent.2] at h
  have hZ : ∀ i j, Z i j * star (Z i j) = 1 := fun i j => hH.phase i (σ j)
  have hentry : ∀ i t j, P i * M * S j * star (P t * M * S j) =
      (Z i j * star (Z t j)) • ((star (H i j) * H t j) • (P i * S j * P t)) := by
    intro i t j
    unfold M
    rw [trans_corner p s, trans_corner p s, star_smul, star_mul, star_star, star_mul, p.adj,
      s.adj, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, ← mul_assoc (P i * S j) (S j) (P t),
      mul_assoc (P i) (S j) (S j), s.idem]
    congr 1
    ring
  have hrows : ∀ i t, P i * M * star M * P t = P i * P t := by
    intro i t
    calc
      _ = ∑ j, P i * M * S j * star (P t * M * S j) := by
        simp only [star_mul, p.adj, s.adj, ← mul_assoc, mul_assoc (P i * M) (S _) (S _),
          s.idem, ← sum_mul, ← mul_sum, s.total, mul_assoc (P i) M D, hM.2]
      _ = _ := by
        simp only [hentry]
        by_cases hit : i = t
        · subst t
          have hp : ∀ j, star (H i j) * H i j = 1 := by intro j; rw [mul_comm, hH.phase]
          simp only [hZ, hp, one_smul, ← sum_mul, ← mul_sum, s.total, p.right]
        · have hf : ∀ j, (star (H i j) * H t j) • (P i * S j * P t) =
              (star (H i i) * H t i) • (P i * S i * P t) := fun j => hc i t hit j i
          simp only [hf, ← sum_smul, p.orth _ _ hit]
          have hz : (∑ j, Z i j * star (Z t j)) = 0 :=
            (Equiv.sum_comp σ (fun j => H i j * star (H t j))).trans (hH.rows i t hit)
          rw [hz, zero_smul]
  change M * star M = D
  calc
    _ = (∑ i, P i) * M * star M * (∑ t, P t) := by
      rw [p.total, hM.1, mul_assoc, hM']
    _ = (∑ i, P i) * (∑ t, P t) := by simp only [sum_mul, mul_sum, hrows]
    _ = D := by rw [p.total, p.parent.1]

omit [StarModule ℂ R] in
theorem as_mask (p : Resolution P) (s : Resolution S) (H Z : I → I → ℂ) :
    mask P S (transition P S H (fun _ _ => 1)) Z = transition P S H Z := by
  have p' : Children 1 P := ⟨p.adj, p.idem, p.orth, p.total⟩
  have s' : Children 1 S := ⟨s.adj, s.idem, s.orth, s.total⟩
  unfold mask
  conv_rhs => unfold transition; rw [sum_comm]
  apply Fintype.sum_congr
  intro j
  rw [diag, sum_mul]
  apply Fintype.sum_congr
  intro i
  rw [smul_mul_assoc, ← mul_assoc, trans_corner p' s', one_mul, smul_smul]

end

variable {D : Matrix X X ℂ} {P S : I → Matrix X X ℂ} {H : I → I → ℂ}
variable {n : ℕ} {Y : Matrix X (Fin n) ℂ}

def comp (Y : Matrix X (Fin n) ℂ) (M : Matrix X X ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Yᴴ * M * Y

omit [DecidableEq X] in
theorem comp_star (Y : Matrix X (Fin n) ℂ) (M : Matrix X X ℂ) :
    star (comp Y M) = comp Y (star M) := by
  simp only [comp, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [DecidableEq X] in
theorem comp_mul (hy : Y * Yᴴ = D) {M : Matrix X X ℂ} (h : M * D = M) (N : Matrix X X ℂ) :
    comp Y M * comp Y N = comp Y (M * N) := by
  unfold comp
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Yᴴ * M) Y Yᴴ, hy,
    Matrix.mul_assoc Yᴴ M D, h, Matrix.mul_assoc Yᴴ M N]

theorem Children.compress (p : Children D P) (hy : Y * Yᴴ = D) (hz : Yᴴ * Y = 1) :
    Resolution (fun i => comp Y (P i)) where
  adj := by intro i; rw [comp_star, p.adj]
  idem := by intro i; rw [comp_mul hy (p.right i), p.idem]
  orth := by
    intro i t h
    rw [comp_mul hy (p.right i), p.orth _ _ h, comp, Matrix.mul_zero, Matrix.zero_mul]
  total := by
    unfold comp
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, p.total, ← hy, ← Matrix.mul_assoc, hz,
      Matrix.one_mul, hz]



theorem comp_transition (p : Children D P) (hy : Y * Yᴴ = D) (S : I → Matrix X X ℂ)
    (H Z : I → I → ℂ) :
    transition (fun i => comp Y (P i)) (fun j => comp Y (S j)) H Z =
      comp Y (transition P S H Z) := by
  simp only [transition, comp_mul hy (p.right _)]
  simp only [comp, Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul]

theorem comp_det (hy : Y * Yᴴ = D) (hz : Yᴴ * Y = 1) {M : Matrix X X ℂ}
    (h : M * D = M) : (1 - D + M).det = (comp Y M).det := by
  have he : 1 - D + M = 1 + (M * Y - Y) * Yᴴ := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hy, h]
    abel
  rw [he, Matrix.det_one_add_mul_comm, Matrix.mul_sub, hz, ← Matrix.mul_assoc,
    add_sub_cancel, comp]

omit [DecidableEq X] in
theorem comp_trace (hy : Y * Yᴴ = D) {M : Matrix X X ℂ} (h : M * D = M) :
    (comp Y M).trace = M.trace := by
  rw [comp, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hy, h]

theorem compressed_permuted (p : Children D P) (s : Children D S) (hH : Hadamard H)
    (hc : Common P S H) (hy : Y * Yᴴ = D) (hz : Yᴴ * Y = 1) :
    Permuted (fun i => comp Y (P i)) (fun j => comp Y (S j))
      (transition (fun i => comp Y (P i)) (fun j => comp Y (S j)) H (fun _ _ => 1)) H := by
  intro σ
  let Z := fun i j => H i (σ j)
  let M := transition P S H Z
  have hu : M * star M = D := transition_unitary p s hH hc σ
  have hm : comp Y M * star (comp Y M) = 1 := by
    rw [comp_star, comp_mul hy (support p s H Z).2, hu]
    unfold comp
    rw [← hy, ← Matrix.mul_assoc, hz, Matrix.one_mul, hz]
  rw [as_mask (p.compress hy hz) (s.compress hy hz), comp_transition p hy]
  exact ⟨mul_eq_one_comm.mp hm, hm⟩

theorem local_gram (p : Resolution P) (s : Resolution S) (hH : Hadamard H) (i j : I) :
    P i * gram S (transition P S H (fun _ _ => 1)) j * P i = P i * S j * P i := by
  have p' : Children 1 P := ⟨p.adj, p.idem, p.orth, p.total⟩
  have s' : Children 1 S := ⟨s.adj, s.idem, s.orth, s.total⟩
  let W := transition P S H (fun _ _ => 1)
  have he : P i * gram S W j * P i = (P i * W * S j) * star (P i * W * S j) := by
    simp only [gram, star_mul, p.adj, Matrix.mul_assoc]
  rw [he]
  unfold W
  have hH' : star (H i j) * H i j = 1 := by rw [mul_comm, hH.phase]
  rw [trans_corner p' s', one_mul, star_smul, star_star, star_mul, p.adj, s.adj,
    smul_mul_assoc, mul_smul_comm, smul_smul, hH', one_smul, ← mul_assoc, mul_assoc (P i),
    s.idem]

variable [DecidableEq I]

/-- Parent formula in the ambient space. Only the common cross-entries
of the dephased Gram system are required, not a choice of parent bases,
trace information, or invertibility of any child block. -/
theorem parent_determinant (p : Children D P) (s : Children D S) (hH : Hadamard H)
    (hc : Common P S H) (hn : 2 < Fintype.card I) :
    ∃ d : ℕ, ∃ r : I → I → ℕ, ∃ c : ℂ, c ≠ 0 ∧
      dim D = Fintype.card I * d + ∑ i, ∑ j, r i j ∧
      (∀ i j, (P i * S j).trace = (r i j : ℂ) + (d : ℂ) / (Fintype.card I : ℂ)) ∧
      ∀ Z : Matrix I I ℂ, (1 - D + transition P S H Z).det = c * Z.det ^ d *
        ∏ i, ∏ j, Z i j ^ r i j := by
  obtain ⟨n,Y,hy,hz⟩ := frame D p.parent.1 p.parent.2
  have pp := p.compress hy hz
  have ss := s.compress hy hz
  obtain ⟨d,r,c,hc0,hd,ht,hdet⟩ := hadamard_determinant pp ss hH
    (compressed_permuted p s hH hc hy hz) hn
  have hdim : dim D = Fintype.card (Fin n) := by
    have h : (dim D : ℂ) = (Fintype.card (Fin n) : ℂ) := by
      rw [← dim_trace D p.parent.1, ← hy, trace_mul_comm, hz, trace_one]
    exact_mod_cast h
  refine ⟨d, r, c, hc0, hdim.trans hd, ?_, ?_⟩
  · intro i j
    have h := ht i j
    rw [local_gram pp ss hH, trace_mul_cycle, pp.idem, comp_mul hy (p.right i),
      comp_trace hy (show P i * S j * D = P i * S j by rw [mul_assoc, s.right])] at h
    exact h
  · intro Z
    have h := hdet Z
    rw [as_mask pp ss H (fun i j => Z i j), comp_transition p hy, ← comp_det hy hz
      (support p s H (fun i j => Z i j)).2] at h
    exact h

#print axioms frame
#print axioms transition_unitary
#print axioms parent_determinant

end Fuglede.Blocks




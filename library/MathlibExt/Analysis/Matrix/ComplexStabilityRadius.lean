/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation

/-!
# Complex distance to instability

For a Hurwitz matrix the resolvent is holomorphic on the closed right half-plane and decays
at infinity. Its norm therefore peaks on the imaginary axis. At that frequency a perturbation
mapping a least right singular vector to its image under the shifted matrix is optimal.
-/

public section

namespace Matrix

open Filter Set Bornology Metric InnerProductSpace
open scoped Matrix.Norms.L2Operator Topology ComplexConjugate InnerProductSpace

namespace StabilityRadius

variable {n : ℕ}
private abbrev M (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
private abbrev V (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))
private noncomputable abbrev op (B : M n) := Matrix.toEuclideanCLM (𝕜 := ℂ) B
private noncomputable abbrev small (B : M n) := B.toEuclideanLin.singularValues n
private abbrev shift (A : M n) (z : ℂ) := z • 1 - A
private abbrev axis (t : ℝ) := (t : ℂ) * Complex.I

-- The final right singular vector has unit norm and realizes the final singular value.
private lemma least_vector (B : M n) : ∃ x : V n, ‖x‖ = 1 ∧ ‖op B x‖ = small B := by
  let T := B.toEuclideanLin
  let h := T.isSymmetric_adjoint_comp_self
  let i := Fin.last n
  let b := h.eigenvectorBasis finrank_euclideanSpace_fin
  have unit : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  refine ⟨b i, unit, (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg _)).mp ?_⟩
  have e := h.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  change (T.adjoint (T (b i))) = _ at e
  have pair := LinearMap.adjoint_inner_right T (b i) (T (b i))
  rw [e, inner_smul_right, inner_self_eq_norm_sq_to_K, unit, inner_self_eq_norm_sq_to_K] at pair
  have sq := T.sq_singularValues_fin finrank_euclideanSpace_fin i
  have r : ((‖T (b i)‖ ^ 2 : ℝ) : ℂ) = (h.eigenvalues finrank_euclideanSpace_fin i : ℂ) := by
    simpa [Complex.ofReal_pow] using pair.symm
  exact (Complex.ofReal_injective r).trans sq.symm

-- Convert a unit-vector residual into a rank-one map of exactly its norm.
private lemma collapse (B : M n) (x : V n) (hx : ‖x‖ = 1) :
    ∃ E : M n, (op E) x = (op B) x ∧ ‖E‖ = ‖(op B) x‖ ∧ ((op B) x ≠ 0 → E.rank = 1) := by
  let F : V n →L[ℂ] V n := rankOne ℂ (op B x) x
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (n + 1))
  let E : M n := e.symm F
  have hE : op E = F := e.apply_symm_apply F
  have nx : x ≠ 0 := fun hz ↦ by simp [hz] at hx
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [hE]; simp [F, rankOne_apply, inner_self_eq_norm_sq_to_K, hx]
  · change ‖op E‖ = _; rw [hE]; simp [F, hx]
  · intro hn
    let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis
    rw [E.rank_eq_finrank_range_toLin b b]
    rw [← toEuclideanLin_eq_toLin_orthonormal]
    change Module.finrank ℂ (op E).toLinearMap.range = 1
    rw [hE, ← Module.rank_eq_one_iff_finrank_eq_one]
    exact rank_rankOne hn nx

private lemma kernel_nonunit (B : M n) {x : V n} (hx : x ≠ 0) (h : op B x = 0) : ¬IsUnit B := by
  intro u; apply hx; apply WithLp.ofLp_injective 2
  apply (mulVec_injective_iff_isUnit.mpr u); rw [WithLp.ofLp_zero, mulVec_zero]
  exact congrArg WithLp.ofLp h

-- A noninjective competitor has last singular value zero. The singular-value perturbation
-- inequality gives the lower bound, without diagonalizing any nearby matrix.
private lemma small_le_perturb (B E : M n) (h : ¬IsUnit (B - E)) : small B ≤ ‖E‖ := by
  let T := (B - E).toEuclideanLin
  have bad : ¬Function.Injective T := by
    intro inj; apply h; apply mulVec_injective_iff_isUnit.mp; intro v w eq
    have e : T (WithLp.toLp 2 v) = T (WithLp.toLp 2 w) := congrArg (WithLp.toLp 2) eq
    exact congrArg WithLp.ofLp (inj e)
  rw [T.injective_iff_forall_lt_finrank_singularValues_pos] at bad
  push Not at bad
  obtain ⟨i, hi, hz⟩ := bad
  rw [finrank_euclideanSpace_fin] at hi
  have zero : T.singularValues n = 0 :=
    le_antisymm ((T.singularValues_antitone (by omega)).trans hz) (T.singularValues_nonneg _)
  have est :=
    MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation.abs_singularValues_sub_le
      B.toEuclideanLin T n
  rw [zero, sub_zero, abs_of_nonneg (B.toEuclideanLin.singularValues_nonneg _)] at est
  have diff : B.toEuclideanLin - T = E.toEuclideanLin := by
    rw [← map_sub]; exact congrArg Matrix.toEuclideanLin (sub_sub_cancel B E)
  rwa [diff] at est

private lemma least_stretch (B : M n) (x : V n) : small B * ‖x‖ ≤ ‖op B x‖ := by
  by_cases zero : x = 0
  · simp [zero]
  let y := ((‖x‖ : ℂ)⁻¹) • x
  have unit : ‖y‖ = 1 := norm_smul_inv_norm zero
  obtain ⟨E, h, hn, _⟩ := collapse B y unit
  have ker : op (B - E) y = 0 := by simp [op, map_sub, h]
  have bad := kernel_nonunit _ (show y ≠ 0 by intro e; simp [e] at unit) ker
  have est := (small_le_perturb B E bad).trans_eq hn
  simpa [y, norm_smul, norm_inv, div_eq_inv_mul, ← le_div_iff₀ (norm_pos_iff.mpr zero)] using est

private lemma cancel (B : M n) (u : IsUnit B) (x : V n) : op B⁻¹ (op B x) = x := by
  change (op B⁻¹ * op B) x = x
  rw [← map_mul, B.nonsing_inv_mul (B.isUnit_iff_isUnit_det.mp u), map_one]; rfl

private lemma inv_norm (B : M n) (u : IsUnit B) : 0 < small B ∧ ‖B⁻¹‖ = (small B)⁻¹ := by
  obtain ⟨x, hx, hit⟩ := least_vector B
  have cancel' := cancel B u x
  have le := (op B⁻¹).le_opNorm (op B x)
  rw [cancel', hx, hit] at le
  have pos : 0 < small B := (B.toEuclideanLin.singularValues_pos_iff_ne_zero _).mpr fun e ↦ by
    change small B = 0 at e; rw [e, mul_zero] at le; linarith
  refine ⟨pos, le_antisymm ?_ ?_⟩
  · rw [cstar_norm_def]; apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr pos.le)
    intro y; have l := least_stretch B (op B⁻¹ y)
    have inv' : op B (op B⁻¹ y) = y := by
      change (op B * op B⁻¹) y = y
      rw [← map_mul, B.mul_nonsing_inv (B.isUnit_iff_isUnit_det.mp u), map_one]; rfl
    rw [inv'] at l
    rw [← div_eq_inv_mul, le_div_iff₀ pos, mul_comm]; exact l
  · change (small B)⁻¹ ≤ ‖op B⁻¹‖; simpa [← one_div] using (div_le_iff₀ pos).mpr le

-- On a large closed half-disk the resolvent is analytic and its norm is maximal on the
-- boundary. Decay excludes the semicircle, because zero already gives a strictly larger value.
private lemma peak (A : M n) (hurwitz : ∀ z ∈ spectrum ℂ A, z.re < 0) :
    ∃ t : ℝ, ∀ z : ℂ, 0 ≤ z.re → ‖resolvent A z‖ ≤ ‖resolvent A (axis t)‖ := by
  let f := resolvent (R := ℂ) A
  have unit (z : ℂ) (hz : 0 ≤ z.re) : IsUnit (algebraMap ℂ (M n) z - A) := by
    by_contra ns; exact (hurwitz z ns).not_ge hz
  have diff (z : ℂ) (hz : 0 ≤ z.re) : DifferentiableAt ℂ f z := by
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ algebraMap ℂ (M n) w - A) z := by
      simp only [Algebra.algebraMap_eq_smul_one]; fun_prop
    exact hd.inverse (unit z hz)
  have p0 : 0 < ‖f 0‖ := norm_pos_iff.mpr <|
    ((spectrum.isUnit_resolvent (a := A) (r := (0 : ℂ))).mp (unit 0 (by simp))).ne_zero
  have van : Tendsto f (cobounded ℂ) (𝓝 0) := spectrum.resolvent_tendsto_cobounded A
  have ev : ∀ᶠ z in cobounded ℂ, ‖f z‖ < ‖f 0‖ := van.norm.eventually_lt_const (by simpa using p0)
  obtain ⟨r, _, far⟩ := (Metric.hasBasis_cobounded_compl_ball (0 : ℂ)).eventually_iff.mp ev
  let R := max 1 r
  let U : Set ℂ := {z | 0 ≤ z.re} ∩ closedBall 0 R
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left ..)
  have cU : IsClosed U :=
    (isClosed_le continuous_const Complex.continuous_re).inter isClosed_closedBall
  have zU : (0 : ℂ) ∈ U := ⟨by simp, mem_closedBall_self hR⟩
  have hol : DiffContOnCl ℂ f U := ⟨fun z hz ↦ (diff z hz.1).differentiableWithinAt,
    fun z hz ↦ (diff z ((cU.closure_eq ▸ hz : z ∈ U).1)).continuousAt.continuousWithinAt⟩
  obtain ⟨w, front, maximum⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (isBounded_closedBall.subset (inter_subset_right : U ⊆ _)) ⟨0, zU⟩ hol
  rw [cU.closure_eq] at maximum
  have win := cU.frontier_subset front
  have outside (z : ℂ) (hz : R ≤ ‖z‖) : ‖f z‖ < ‖f 0‖ := far (x := z) (by
    simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using
      (le_max_right 1 r).trans hz)
  have near : ‖w‖ < R := lt_of_not_ge fun h ↦ (outside w h).not_ge (maximum zU)
  have re0 : w.re = 0 := le_antisymm (le_of_not_gt fun hp ↦ ?_) win.1
  · refine ⟨w.im, ?_⟩; intro z hz
    have wrepr : axis w.im = w := by apply Complex.ext <;> simp [axis, re0]
    rw [wrepr]; by_cases h : ‖z‖ ≤ R
    · exact maximum ⟨hz, by simpa [Metric.mem_closedBall] using h⟩
    · exact (outside z (le_of_not_ge h)).le.trans (maximum zU)
  · have openpart : IsOpen ({z : ℂ | 0 < z.re} ∩ ball 0 R) :=
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
    exact front.2 <| mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset
      (openpart.mem_nhds ⟨hp, by simpa [Metric.mem_ball] using near⟩)
      (fun (z : ℂ) (hz : 0 < z.re ∧ z ∈ ball 0 R) ↦ ⟨hz.1.le, ball_subset_closedBall hz.2⟩)

end StabilityRadius

open StabilityRadius in
/-- **Complex distance to instability.** If the complex spectrum of $A$ lies in the open
left half-plane, the least operator $2$-norm of a perturbation moving an eigenvalue into the
closed right half-plane equals $\min_{t\in\mathbb R}\sigma_{\min}(itI-A)$. Both minima are
attained: a complex rank-one minimizer puts an eigenvalue at $it$ for a minimizing frequency $t$.

Source: E. Mengi, *Large-scale and global maximization of the distance to instability*, SIAM
J. Matrix Anal. Appl. 39 (2018), 1776–1809, [DOI](https://doi.org/10.1137/18M1177019),
[arXiv:1803.08712v3](https://arxiv.org/pdf/1803.08712v3), §1 p. 1, display before (1),
for the operator-norm and imaginary-axis minima.

Source: C. Van Loan, *How near is a stable matrix to an unstable matrix?*, Contemp. Math. 47
(1985), 465–478, [DOI](https://doi.org/10.1090/conm/047/828319),
[Cornell report TR 84-649](https://hdl.handle.net/1813/6488), §1 pp. 2–3, (1.1) and its
minimizer, and §2 p. 6 before (2.1). Van Loan uses Frobenius norm; the rank-one singular-vector
construction here attains the operator-norm minimum. -/
theorem exists_rank_one_complex_stability_radius {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hurwitz : ∀ z ∈ spectrum ℂ A, z.re < 0) :
    let s (t : ℝ) := (((t : ℂ) * Complex.I) • 1 - A).toEuclideanLin.singularValues n
    ∃ (t : ℝ) (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), E.rank = 1 ∧
      (t : ℂ) * Complex.I ∈ spectrum ℂ (A + E) ∧ ‖E‖ = s t ∧
      (∀ w, s t ≤ s w) ∧ ∀ D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        (∃ z ∈ spectrum ℂ (A + D), 0 ≤ z.re) → ‖E‖ ≤ ‖D‖ := by
  intro s
  have unit (z : ℂ) (hz : 0 ≤ z.re) : IsUnit (shift A z) := by
    have bad : z ∉ spectrum ℂ A := fun e ↦ (hurwitz z e).not_ge hz
    simpa [shift, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using bad
  have on (t : ℝ) : 0 ≤ (axis t).re := by simp [axis]
  obtain ⟨t, top⟩ := peak A hurwitz
  let B := shift A (axis t)
  have atMin (z : ℂ) (hz : 0 ≤ z.re) : small B ≤ small (shift A z) := by
    have cmp := top z hz
    have eu (w : ℂ) : resolvent A w = (shift A w)⁻¹ := by
      simp [resolvent, shift, nonsing_inv_eq_ringInverse, Algebra.algebraMap_eq_smul_one]
    rw [eu, eu, (inv_norm _ (unit z hz)).2, (inv_norm _ (unit _ (on t))).2] at cmp
    exact (inv_le_inv₀ (inv_norm _ (unit z hz)).1 (inv_norm _ (unit _ (on t))).1).mp cmp
  obtain ⟨x, hx, hit⟩ := least_vector B
  obtain ⟨E, image, norm, rank⟩ := collapse B x hx
  have pos := (inv_norm B (unit _ (on t))).1
  have bad (z : ℂ) (D : M n) : z ∈ spectrum ℂ (A + D) ↔ ¬IsUnit (shift A z - D) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, sub_add_eq_sub_sub]
  refine ⟨t, E, rank (norm_pos_iff.mp (hit ▸ pos)), (bad _ _).mpr ?_, norm.trans hit,
    fun w ↦ atMin _ (on w), ?_⟩
  · apply kernel_nonunit (B - E) (x := x) (by intro e; simp [e] at hx)
    simp [op, map_sub, image]
  · rintro D ⟨z, hz, hr⟩; rw [norm, hit]
    exact (atMin z hr).trans (small_le_perturb _ _ ((bad z D).mp hz))

end Matrix

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.QuadraticApproximation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Points where a paraboloid touches a graph from above

For a smooth function $f$ on the unit ball of $\mathbb{R}^4$, this file defines the set of points at
which a paraboloid of a given opening $a$ touches the graph from above. If $a > 0$,
$|f| \le \Lambda$ and $4 \Lambda \le a \delta^2$ with $0 < \delta \le 1/4$, then the integral
over this set of the absolute value of the Jacobian determinant of the vertex map is at least the
volume of the ball of radius $1/4 - \delta$ (`measure_contact`).
-/

@[expose] public section

open Set Metric Filter ContDiff MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

namespace MathlibExt.Analysis.PDE.SigmaTwo.Internal

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

local notation "𝔹" => ball (0 : ℝ⁴) 1

/-- The standard orthonormal basis of `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable abbrev stdBasis : OrthonormalBasis (Fin 4) ℝ ℝ⁴ := EuclideanSpace.basisFun (Fin 4) ℝ

private noncomputable def gradVec (f : ℝ⁴ → ℝ) (x : ℝ⁴) : ℝ⁴ :=
  ∑ i, pd (stdBasis i) f x • stdBasis i

/-- The Hessian of `f` at `x`, as a continuous linear map. -/
noncomputable def hessMap (f : ℝ⁴ → ℝ) (x : ℝ⁴) : ℝ⁴ →L[ℝ] ℝ⁴ :=
  ∑ i, (fderiv ℝ (pd (stdBasis i) f) x).smulRight (stdBasis i)

variable {f : ℝ⁴ → ℝ} {x v w : ℝ⁴} {a Λ : ℝ}

private lemma inner_gradVec : ⟪gradVec f x, v⟫ = pd v f x := by
  rw [gradVec, sum_inner]
  conv_rhs => rw [pd, ← stdBasis.sum_repr v, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, map_smul, smul_eq_mul, stdBasis.repr_apply_apply, pd]
  ring

private lemma hasFDerivAt_gradVec (hf : ContDiffOn ℝ ∞ f 𝔹) (hx : x ∈ 𝔹) :
    HasFDerivAt (gradVec f) (hessMap f x) x := by
  unfold gradVec hessMap
  refine HasFDerivAt.fun_sum fun i _ => ?_
  exact (((contDiffOn_pd isOpen_ball hf _).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt.smul_const _

private lemma inner_hessMap (hf : ContDiffOn ℝ ∞ f 𝔹) (hx : x ∈ 𝔹) :
    ⟪hessMap f x v, w⟫ = pd v (pd w f) x := by
  have h1 : hessMap f x v = ∑ i, pd v (pd (stdBasis i) f) x • stdBasis i := by
    simp only [hessMap, sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  rw [h1, sum_inner, pd_pd_eq isOpen_ball hf hx]
  conv_rhs => rw [← stdBasis.sum_repr w, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, map_smul, smul_eq_mul, stdBasis.repr_apply_apply,
    pd_pd_eq isOpen_ball hf hx]
  ring

private lemma det_of_eigen (T : ℝ⁴ →L[ℝ] ℝ⁴) (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (m : Fin 4 → ℝ)
    (h : ∀ i, T (e i) = m i • e i) : T.det = ∏ i, m i := by
  have h1 : LinearMap.toMatrix e.toBasis e.toBasis (T : ℝ⁴ →ₗ[ℝ] ℝ⁴) = Matrix.diagonal m := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have h2 : (T : ℝ⁴ →ₗ[ℝ] ℝ⁴) (e.toBasis j) = m j • e j := by
      rw [e.coe_toBasis]
      exact h j
    rw [h2, map_smul, Matrix.diagonal_apply]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    rw [OrthonormalBasis.coe_toBasis_repr_apply, e.repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix e.toBasis, h1, Matrix.det_diagonal]

/-- If `f` is smooth on the unit ball and its Hessian at a point `x` of the ball has eigenvalues
`l i`, then `det (id - c • hessMap f x) = ∏ i, (1 - c * l i)`. -/
lemma det_contact (hf : ContDiffOn ℝ ∞ f 𝔹) (hx : x ∈ 𝔹) {e : OrthonormalBasis (Fin 4) ℝ ℝ⁴}
    {l : Fin 4 → ℝ} (hl : ∀ i j, pd (e j) (pd (e i) f) x = if i = j then l i else 0) (c : ℝ) :
    (ContinuousLinearMap.id ℝ ℝ⁴ - c • hessMap f x).det = ∏ i, (1 - c * l i) := by
  refine det_of_eigen _ e _ fun i => ?_
  have h1 : hessMap f x (e i) = l i • e i := by
    refine InnerProductSpace.ext_inner_right_basis e.toBasis fun j => ?_
    rw [e.coe_toBasis, inner_hessMap hf hx, pd_comm isOpen_ball hf hx, hl, real_inner_smul_left,
      e.inner_eq_ite]
    split_ifs <;> simp
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, h1]
  module

-- The paraboloid lies above the graph of `f` on the closed ball of radius `1 / 2`.
/-- The points of `closedBall 0 (1 / 4)` at which a paraboloid of opening `a` touches the graph of
`f` from above on `closedBall 0 (1 / 2)`. -/
def touchAbove (f : ℝ⁴ → ℝ) (a : ℝ) : Set ℝ⁴ :=
  {x ∈ closedBall 0 (1 / 4) | ∀ z ∈ closedBall (0 : ℝ⁴) (1 / 2),
    f z ≤ quadPoly x (f x) (fderiv ℝ f x) 0 (a / 2) z}

/-- The set `touchAbove f a` lies in the closed ball of radius `1 / 4` about the origin. -/
lemma touchAbove_subset : touchAbove f a ⊆ closedBall 0 (1 / 4) := fun _ hx => hx.1

/-- If `f` is smooth on the open unit ball, the set `touchAbove f a` is closed. -/
lemma isClosed_touchAbove (hf : ContDiffOn ℝ ∞ f 𝔹) : IsClosed (touchAbove f a) := by
  have h1 : touchAbove f a = closedBall 0 (1 / 4) ∩ ⋂ z ∈ closedBall (0 : ℝ⁴) (1 / 2),
      (closedBall 0 (1 / 4) ∩
        (fun x => quadPoly x (f x) (fderiv ℝ f x) 0 (a / 2) z - f z) ⁻¹' Ici 0) := by
    ext x
    simp only [touchAbove, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Ici,
      sub_nonneg]
    exact ⟨fun h => ⟨h.1, fun z hz => ⟨h.1, h.2 z hz⟩⟩, fun h => ⟨h.1, fun z hz => (h.2 z hz).2⟩⟩
  rw [h1]
  refine isClosed_closedBall.inter (isClosed_biInter fun z _ => ?_)
  refine ContinuousOn.preimage_isClosed_of_isClosed ?_ isClosed_closedBall isClosed_Ici
  have hsub : closedBall (0 : ℝ⁴) (1 / 4) ⊆ 𝔹 := closedBall_subset_ball (by norm_num)
  have h2 : ContinuousOn f (closedBall 0 (1 / 4)) := hf.continuousOn.mono hsub
  have h3 : ContinuousOn (fderiv ℝ f) (closedBall 0 (1 / 4)) :=
    (hf.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).continuousOn.mono hsub
  have h4 : ContinuousOn (fun x : ℝ⁴ => z - x) (closedBall 0 (1 / 4)) := by fun_prop
  unfold quadPoly
  simp only [zero_apply, zero_div, add_zero]
  exact ((h2.add (h3.clm_apply h4)).add (continuousOn_const.mul (h4.norm.pow 2))).sub
    continuousOn_const

/-- If `f` is smooth on the unit ball, `pd v (pd v f) x ≤ a * ‖v‖ ^ 2` for `x ∈ touchAbove f a`. -/
lemma touchAbove_second (hf : ContDiffOn ℝ ∞ f 𝔹) (hx : x ∈ touchAbove f a) (v : ℝ⁴) :
    pd v (pd v f) x ≤ a * ‖v‖ ^ 2 := by
  have hx1 : x ∈ 𝔹 := closedBall_subset_ball (by norm_num) hx.1
  have hmem : closedBall (0 : ℝ⁴) (1 / 2) ∈ 𝓝 x := by
    refine mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall
    exact closedBall_subset_ball (by norm_num) hx.1
  have hmax : IsLocalMax (fun z => f z - quadPoly x (f x) (fderiv ℝ f x) 0 (a / 2) z) x := by
    filter_upwards [hmem] with z hz
    have h1 := hx.2 z hz
    have h2 : quadPoly x (f x) (fderiv ℝ f x) 0 (a / 2) x = f x := by simp [quadPoly]
    rw [h2]
    linarith
  have hU : IsOpen 𝔹 := isOpen_ball
  have h3 := (max_test (v := v) hmax
    (P1 := fun z => pd v f z - pd v (quadPoly x (f x) (fderiv ℝ f x) 0 (a / 2)) z)
    (P2 := pd v (pd v f) x - pd v (pd v (quadPoly x (f x) (fderiv ℝ f x) 0 (a / 2))) x)
    (by
      filter_upwards [hU.mem_nhds hx1] with z hz
      exact (hasDerivAt_line hU hf hz v).fun_sub
        (hasDerivAt_line hU contDiff_quadPoly.contDiffOn hz v))
    ((hasDerivAt_line hU (contDiffOn_pd hU hf v) hx1 v).fun_sub
      (hasDerivAt_line hU (contDiffOn_pd hU contDiff_quadPoly.contDiffOn v) hx1 v))).2
  rw [pd_pd_quadPoly] at h3
  simp only [zero_apply] at h3
  linarith

-- If `|f| ≤ Λ` on the unit ball, `0 < a`, `0 < δ ≤ 1 / 4` and `4 Λ ≤ a δ ^ 2`, every point of the
-- closed ball of radius `1 / 4 - δ` is the vertex of a paraboloid of opening `a` which touches the
-- graph of `f` from above.
private lemma exists_contact (hf : ContDiffOn ℝ ∞ f 𝔹) (hΛ : ∀ x ∈ 𝔹, |f x| ≤ Λ) (ha : 0 < a)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hδa : 4 * Λ ≤ a * δ ^ 2) {p : ℝ⁴}
    (hp : p ∈ closedBall 0 (1 / 4 - δ)) : ∃ x ∈ touchAbove f a, x - a⁻¹ • gradVec f x = p := by
  have hU : IsOpen 𝔹 := isOpen_ball
  have hp' : ‖p‖ ≤ 1 / 4 - δ := by rwa [mem_closedBall_zero_iff] at hp
  have hp2 : p ∈ closedBall (0 : ℝ⁴) (1 / 2) := by
    rw [mem_closedBall_zero_iff]; linarith
  have hsub : closedBall (0 : ℝ⁴) (1 / 2) ⊆ 𝔹 := closedBall_subset_ball (by norm_num)
  have hc : ContinuousOn (fun z => f z - quadPoly p 0 0 0 (a / 2) z) (closedBall 0 (1 / 2)) :=
    (hf.continuousOn.mono hsub).sub contDiff_quadPoly.continuous.continuousOn
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall (0 : ℝ⁴) (1 / 2)).exists_isMaxOn ⟨p, hp2⟩ hc
  have hq : ∀ z, quadPoly p 0 0 0 (a / 2) z = a / 2 * ‖z - p‖ ^ 2 := fun z => by simp [quadPoly]
  have hxp : ‖x - p‖ ≤ δ := by
    have h1 : f p - quadPoly p 0 0 0 (a / 2) p ≤ f x - quadPoly p 0 0 0 (a / 2) x := hmax hp2
    rw [hq, hq, sub_self, norm_zero] at h1
    have h2 := (abs_le.mp (hΛ p (hsub hp2))).1
    have h3 := (abs_le.mp (hΛ x (hsub hx))).2
    have h4 : a * ‖x - p‖ ^ 2 ≤ a * δ ^ 2 := by linarith
    have h5 := le_of_mul_le_mul_left h4 ha
    exact abs_le_of_sq_le_sq' h5 hδ.le |>.2
  have hx4 : ‖x‖ ≤ 1 / 4 := by
    calc ‖x‖ = ‖(x - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ 1 / 4 := by linarith
  have hx4' : x ∈ closedBall (0 : ℝ⁴) (1 / 4) := by rwa [mem_closedBall_zero_iff]
  have hx1 : x ∈ 𝔹 := closedBall_subset_ball (by norm_num) hx4'
  have hxb : x ∈ ball (0 : ℝ⁴) (1 / 2) := by rw [mem_ball_zero_iff]; linarith
  have hlm : IsLocalMax (fun z => f z - quadPoly p 0 0 0 (a / 2) z) x :=
    (hmax.of_subset ball_subset_closedBall).isLocalMax (isOpen_ball.mem_nhds hxb)
  have hgrad : ∀ v, pd v f x = a * ⟪x - p, v⟫ := fun v => by
    have h1 := (max_test (v := v) hlm
      (P1 := fun z => pd v f z - pd v (quadPoly p 0 0 0 (a / 2)) z)
      (P2 := pd v (pd v f) x - pd v (pd v (quadPoly p 0 0 0 (a / 2))) x)
      (by
        filter_upwards [hU.mem_nhds hx1] with z hz
        exact (hasDerivAt_line hU hf hz v).fun_sub
          (hasDerivAt_line hU contDiff_quadPoly.contDiffOn hz v))
      ((hasDerivAt_line hU (contDiffOn_pd hU hf v) hx1 v).fun_sub
        (hasDerivAt_line hU (contDiffOn_pd hU contDiff_quadPoly.contDiffOn v) hx1 v))).1
    simp only [pd_quadPoly, zero_apply] at h1
    linarith
  refine ⟨x, ⟨hx4', fun z hz => ?_⟩, ?_⟩
  · have h1 : f z - quadPoly p 0 0 0 (a / 2) z ≤ f x - quadPoly p 0 0 0 (a / 2) x := hmax hz
    rw [hq, hq] at h1
    have h2 : fderiv ℝ f x (z - x) = a * ⟪x - p, z - x⟫ := hgrad (z - x)
    have h3 : ‖z - p‖ ^ 2 = ‖x - p‖ ^ 2 + 2 * ⟪x - p, z - x⟫ + ‖z - x‖ ^ 2 := by
      rw [← norm_add_sq_real]
      congr 2
      abel
    rw [quadPoly, h2]
    simp only [zero_apply, zero_div, add_zero]
    rw [h3] at h1
    linarith
  · have h1 : gradVec f x = a • (x - p) := by
      refine ext_inner_right ℝ fun v => ?_
      rw [inner_gradVec, hgrad, real_inner_smul_left]
    rw [h1, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    abel

-- Here `|f| ≤ Λ` on the unit ball, and `D` bounds the Jacobian determinant of the vertex map at the
-- points of `touchAbove f a`.
/-- For smooth `f` with `|f| ≤ Λ` in `ball 0 1`, `a > 0`, `0 < δ ≤ 1 / 4`, `4 * Λ ≤ a * δ ^ 2` and
`hD`, `∫⁻ x in touchAbove f a, ENNReal.ofReal (D x) ≥ volume (closedBall 0 (1 / 4 - δ))`. -/
lemma measure_contact (hf : ContDiffOn ℝ ∞ f 𝔹) (hΛ : ∀ x ∈ 𝔹, |f x| ≤ Λ) (ha : 0 < a) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hδa : 4 * Λ ≤ a * δ ^ 2) {D : ℝ⁴ → ℝ}
    (hD : ∀ x ∈ touchAbove f a,
      |(ContinuousLinearMap.id ℝ ℝ⁴ - a⁻¹ • hessMap f x).det| ≤ D x) :
    volume (closedBall (0 : ℝ⁴) (1 / 4 - δ)) ≤ ∫⁻ x in touchAbove f a, ENNReal.ofReal (D x) := by
  have hm : MeasurableSet (touchAbove f a) := (isClosed_touchAbove hf).measurableSet
  have h1 : closedBall (0 : ℝ⁴) (1 / 4 - δ) ⊆
      (fun x => x - a⁻¹ • gradVec f x) '' touchAbove f a :=
    fun p hp => exists_contact hf hΛ ha hδ hδ1 hδa hp
  calc volume (closedBall (0 : ℝ⁴) (1 / 4 - δ))
      ≤ volume ((fun x => x - a⁻¹ • gradVec f x) '' touchAbove f a) := measure_mono h1
    _ ≤ ∫⁻ x in touchAbove f a,
          ENNReal.ofReal |(ContinuousLinearMap.id ℝ ℝ⁴ - a⁻¹ • hessMap f x).det| := by
        refine addHaar_image_le_lintegral_abs_det_fderiv volume hm fun x hx => ?_
        have hx1 : x ∈ 𝔹 := closedBall_subset_ball (by norm_num) hx.1
        exact ((hasFDerivAt_id x).sub
          ((hasFDerivAt_gradVec hf hx1).const_smul a⁻¹)).hasFDerivWithinAt
    _ ≤ ∫⁻ x in touchAbove f a, ENNReal.ofReal (D x) := by
        refine setLIntegral_mono' hm fun x hx => ENNReal.ofReal_le_ofReal (hD x hx)

end MathlibExt.Analysis.PDE.SigmaTwo.Internal

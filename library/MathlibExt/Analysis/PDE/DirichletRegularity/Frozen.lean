/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MathlibExt.Analysis.FriedrichsMollifier
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local oscillation of a gradient for frozen diffusion

Use the weak curl and flux equations directly on the residual gradient, after subtracting a
constant gradient and extending by zero. Odd reflection of the potential corresponds to
subtracting the pullback of its gradient. The zero trace is used through the curl equation for
the zero extension. The smoothing argument needs no pointwise values on the reflecting plane.
-/

open MeasureTheory Metric Set Filter
open scoped ContDiff RealInnerProductSpace Topology InnerProduct
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

noncomputable section

namespace MathlibExt.Analysis.PDE.DirichletRegularity.Frozen

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {d : ℕ} {G : E d → E d} {r t : ℝ} {x n : E d}

/-- The weak curl equation in the open ball of radius `r` at zero, and the weak flux
condition with coefficient `A`. For `n ≠ 0` the integrable field vanishes in the negative
half-space and the flux tests vanish on the plane. For `n = 0` the flux tests are unrestricted. -/
@[expose] public def FrozenField (r : ℝ) (n : E d) (A : E d →L[ℝ] E d) (G : E d → E d) : Prop :=
  Integrable G ∧ (n ≠ 0 → ∀ y, ⟪n, y⟫ < 0 → G y = 0) ∧
    (∀ φ, IsTestFunctionOn (ball 0 r) φ → ∀ v w : E d,
      (∫ y, ⟪v, G y⟫ * fderiv ℝ φ y w) = ∫ y, ⟪w, G y⟫ * fderiv ℝ φ y v) ∧
    ∀ φ, IsTestFunctionOn (ball 0 r) φ → (n ≠ 0 → ∀ y, ⟪n, y⟫ = 0 → φ y = 0) →
      (∫ y, fderiv ℝ φ y (A (G y))) = 0

/-- The curl condition in `FrozenField` follows from the weak gradient formula on the ball.
Here `G` is integrable, vanishes on the negative side when `n ≠ 0`, and `A G` has zero flux
pairing with compact smooth tests, restricted for `n ≠ 0` to tests vanishing on the plane.
The gradient identity is tested on the whole ball. No trace condition on `u` is assumed. -/
public theorem of_weak_gradient (u : E d → ℝ) (A : E d →L[ℝ] E d) (hg : Integrable G)
    (hz : n ≠ 0 → ∀ y, ⟪n, y⟫ < 0 → G y = 0)
    (hu : ∀ φ, IsTestFunctionOn (ball 0 r) φ → ∀ v : E d,
      (∫ y, ⟪v, G y⟫ * φ y) = -∫ y, u y * fderiv ℝ φ y v)
    (hA : ∀ φ, IsTestFunctionOn (ball 0 r) φ → (n ≠ 0 → ∀ y, ⟪n, y⟫ = 0 → φ y = 0) →
      (∫ y, fderiv ℝ φ y (A (G y))) = 0) : FrozenField r n A G := by
  refine ⟨hg, hz, ?_, hA⟩
  intro φ hφ v w
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.1.fderiv_right (by simp)
  have ht (z : E d) : IsTestFunctionOn (ball 0 r) (fun y => fderiv ℝ φ y z) :=
    ⟨hd.clm_apply contDiff_const, hφ.2.1.fderiv_apply ℝ _,
      (tsupport_fderiv_apply_subset ℝ z).trans hφ.2.2⟩
  rw [hu _ (ht w) v, hu _ (ht v) w]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have he (z p : E d) : fderiv ℝ (fun a => fderiv ℝ φ a z) y p =
      fderiv ℝ (fderiv ℝ φ) y p z := by
    rw [fderiv_clm_apply (hd.differentiable (by simp) y) (differentiableAt_const z)]
    simp
  rw [he, he, (hφ.1.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w]

private abbrev IdOp (d : ℕ) := ContinuousLinearMap.id ℝ (E d)

open MathlibExt.Analysis.FriedrichsMollifierWanted (friedrichsMollifierAnyDim)

private def kernel : E d → ℝ := (friedrichsMollifierAnyDim d).1

private lemma kernel_smooth (d : ℕ) : ContDiff ℝ ∞ (kernel (d := d)) :=
  (friedrichsMollifierAnyDim d).2.1.1

private lemma kernel_zero (hx : 1 ≤ ‖x‖) : kernel x = 0 := by
  obtain ⟨_, _, _, hz, _⟩ := (friedrichsMollifierAnyDim d).2.2.1
  exact hz x hx

private lemma kernel_mass (d : ℕ) : (∫ y : E d, kernel y) = 1 := by
  obtain ⟨_, _, _, _, hm⟩ := (friedrichsMollifierAnyDim d).2.2.1
  exact hm

private lemma kernel_support (d : ℕ) : tsupport (kernel (d := d)) ⊆ closedBall 0 1 := by
  refine closure_minimal (Function.support_subset_iff'.mpr fun y hy => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff, not_le] at hy
  exact kernel_zero hy.le

private lemma kernel_radial (x v w : E d) :
    ⟪v, x⟫ * fderiv ℝ kernel x w = ⟪w, x⟫ * fderiv ℝ kernel x v := by
  let g : ℝ → ℝ := fun s =>
    (∫ y : E d, expNegInvGlue (1 - ‖y‖ ^ 2))⁻¹ * expNegInvGlue (1 - s)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  have H := ((hg.differentiable (by simp)) (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
    (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
  change ⟪v, x⟫ * fderiv ℝ (g ∘ fun z : E d => ‖id z‖ ^ 2) x w =
    ⟪w, x⟫ * fderiv ℝ (g ∘ fun z : E d => ‖id z‖ ^ 2) x v
  rw [H.fderiv]
  simp [real_inner_comm x]
  ring

private def weight (x : E d) (t : ℝ) (y : E d) := kernel (t • (y - x))

private def moment (x : E d) (t : ℝ) (v y : E d) := ⟪v, y - x⟫ * weight x t y

private lemma moment_test (ht : 0 < t) (hx : ‖x‖ + t⁻¹ < r) (v : E d) :
    IsTestFunctionOn (ball 0 r) (moment x t v) := by
  have hs : tsupport (moment x t v) ⊆ closedBall x t⁻¹ := by
    refine closure_minimal (Function.support_subset_iff'.mpr fun y hy => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_eq_norm, not_le] at hy
    have hh : 1 ≤ ‖t • (y - x)‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, mul_comm, ← inv_le_iff_one_le_mul₀ ht]
      exact hy.le
    rw [moment, weight, kernel_zero hh, mul_zero]
  refine ⟨?_, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs, ?_⟩
  · exact ((innerSL ℝ v).contDiff.comp (contDiff_id.sub contDiff_const)).mul
      ((kernel_smooth d).comp ((contDiff_id.sub contDiff_const).const_smul t))
  · intro y hy
    have h := mem_closedBall.mp (hs hy)
    rw [dist_eq_norm] at h
    exact mem_ball_zero_iff.mpr (by linarith [norm_sub_norm_le y x])

private lemma moment_deriv (x : E d) (t : ℝ) (v y w : E d) :
    fderiv ℝ (moment x t v) y w = ⟪v, w⟫ * weight x t y +
      ⟪v, y - x⟫ * fderiv ℝ kernel (t • (y - x)) (t • w) := by
  have ha := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
  have hb := (innerSL ℝ v).hasFDerivAt.comp y ha
  have hc := ((kernel_smooth d).differentiable (by simp) (t • (y - x))).hasFDerivAt.comp y
    (ha.const_smul t)
  have H := hb.mul hc
  change fderiv ℝ (((innerSL ℝ v) ∘ (fun a => id a - x)) *
    (kernel ∘ (t • fun a => id a - x))) y w = _
  rw [H.fderiv]
  simp [weight, add_comm, mul_comm]

private lemma moment_symm (x : E d) (t : ℝ) (v y w : E d) :
    fderiv ℝ (moment x t v) y w = fderiv ℝ (moment x t w) y v := by
  have h := kernel_radial (t • (y - x)) v w
  simp only [real_inner_smul_right] at h
  rw [moment_deriv, moment_deriv, real_inner_comm v w, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← mul_assoc, mul_comm _ t, mul_comm _ t, h]

private def traceWeight (x : E d) (t : ℝ) (y : E d) :=
  d * weight x t y + fderiv ℝ kernel (t • (y - x)) (t • (y - x))

private lemma moment_trace (x : E d) (t : ℝ) (y : E d) (b : OrthonormalBasis (Fin d) ℝ (E d)) :
    ∑ i, fderiv ℝ (moment x t (b i)) y (b i) = traceWeight x t y := by
  simp only [moment_deriv, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow,
    one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, traceWeight]
  congr 1
  have H := congrArg (fun z => fderiv ℝ kernel (t • (y - x)) (t • z)) (b.sum_repr (y - x))
  simpa only [Finset.smul_sum, OrthonormalBasis.repr_apply_apply, map_sum, smul_comm t,
    map_smul, smul_eq_mul] using H

private lemma test_pair {φ : E d → ℝ} (hφ : IsTestFunctionOn (ball 0 r) φ)
    (hG : Integrable G) (v w : E d) : Integrable (fun y => ⟪v, G y⟫ * fderiv ℝ φ y w) := by
  have hc := hφ.1.continuous_fderiv (by simp)
  obtain ⟨B, hb⟩ := (hφ.2.1.fderiv ℝ).exists_bound_of_continuous hc
  simp_rw [mul_comm ⟪v, G _⟫]
  exact (hG.const_inner v).bdd_mul (hc.clm_apply continuous_const).aestronglyMeasurable
    (Eventually.of_forall fun y => (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)))

private lemma trace_identity (h : FrozenField r 0 (IdOp d) G)
    (ht : 0 < t) (hx : ‖x‖ + t⁻¹ < r) (v : E d) :
    (∫ y, ⟪v, G y⟫ * traceWeight x t y) = 0 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have H := fun z : E d => moment_test ht hx z
  simp_rw [← moment_trace x t _ b, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => test_pair (H (b i)) h.1 v (b i)]
  simp_rw [fun i => h.2.2.1 _ (H (b i)) v (b i)]
  rw [← integral_finsetSum _ fun i _ => test_pair (H (b i)) h.1 (b i) v]
  convert h.2.2.2 _ (H v) (by simp) using 1
  congr 1
  funext y
  have e := congrArg (fderiv ℝ (moment x t v) y) (b.sum_repr (G y))
  simp only [map_sum, OrthonormalBasis.repr_apply_apply, map_smul, smul_eq_mul] at e
  simpa only [moment_symm x t v y, IdOp, ContinuousLinearMap.id_apply] using e

private def smooth (G : E d → E d) (x : E d) (t : ℝ) :=
  ∫ y, (t ^ d * weight x t y) • G y

private lemma kernel_compact (d : ℕ) : HasCompactSupport (kernel (d := d)) :=
  (friedrichsMollifierAnyDim d).2.1.2.1

private lemma smooth_integrable (hG : Integrable G) (x : E d) (t : ℝ) :
    Integrable fun y => (t ^ d * weight x t y) • G y := by
  have hk := (kernel_smooth d).continuous
  obtain ⟨B, hb⟩ := (kernel_compact d).exists_bound_of_continuous hk
  exact hG.bdd_smul (φ := fun y => t ^ d * weight x t y) (‖t ^ d‖ * B)
    (by unfold weight; fun_prop) (Eventually.of_forall fun y => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))

private lemma scale_deriv (x y : E d) (ht : 0 < t) :
    HasDerivAt (fun s => s ^ d * weight x s y) (t ^ d / t * traceWeight x t y) t := by
  have ha : HasDerivAt (fun s : ℝ => s • (y - x)) (y - x) t := by
    simpa using (hasDerivAt_id' t).smul_const (y - x)
  have hb := ((kernel_smooth d).differentiable (by simp) (t • (y - x))).hasFDerivAt
    |>.comp_hasDerivAt t ha
  convert (hasDerivAt_pow d t).mul hb using 1
  · rfl
  simp only [traceWeight, weight, map_smul, smul_eq_mul, Function.comp_apply]
  cases d with
  | zero => simp [Subsingleton.elim (y - x) (0 : E 0)]
  | succ d => simp only [pow_succ, Nat.succ_sub_one]; field_simp

private lemma scale_constant (h : FrozenField r 0 (IdOp d) G)
    (ht : 0 < t) (hx : ‖x‖ + t⁻¹ < r) : HasDerivAt (smooth G x) 0 t := by
  let L := fun z : E d => d * kernel z + fderiv ℝ kernel z z
  have hk := (kernel_smooth d).continuous
  have hd := (kernel_smooth d).continuous_fderiv (by simp)
  have hl : Continuous L := by unfold L; fun_prop
  have hc : HasCompactSupport L := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz => ?_
    have hz' : z ∉ tsupport kernel := fun hz' => hz (kernel_support d hz')
    simp [L, image_eq_zero_of_notMem_tsupport hz', fderiv_of_notMem_tsupport ℝ hz']
  obtain ⟨B, hb⟩ := hc.exists_bound_of_continuous hl
  let J := fun s : ℝ => s ^ d / s
  obtain ⟨A, ha⟩ := (isCompact_Icc (a := t / 2) (b := 2 * t)).exists_bound_of_continuousOn
    (show ContinuousOn J (Icc (t / 2) (2 * t)) from
      (continuousOn_id.pow _).div continuousOn_id (fun s hs => ne_of_gt (by
        change 0 < s; linarith [hs.1])))
  let F := fun (s : ℝ) (y : E d) => (s ^ d * weight x s y) • G y
  let F' := fun (s : ℝ) (y : E d) => (J s * L (s • (y - x))) • G y
  have hf := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := volume) (bound := fun y => A * B * ‖G y‖)
    (Icc_mem_nhds (show t / 2 < t by linarith) (show t < 2 * t by linarith))
    (Eventually.of_forall fun s => (smooth_integrable h.1 x s).aestronglyMeasurable)
    (smooth_integrable h.1 x t)
    ((show Continuous fun y => J t * L (t • (y - x)) by fun_prop).aestronglyMeasurable.smul
      h.1.aestronglyMeasurable)
    (Eventually.of_forall fun y s hs => by
      simp only [F', norm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (ha s hs) (hb _) (norm_nonneg _)
        ((norm_nonneg _).trans (ha s hs))) (norm_nonneg _))
    (h.1.norm.const_mul _) (Eventually.of_forall fun y s hs =>
      (scale_deriv x y (show 0 < s by linarith [hs.1])).smul_const (G y))
  have hz : (∫ y, F' t y) = 0 := by
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hf.1
    intro v
    change (∫ y, ⟪v, (J t * traceWeight x t y) • G y⟫) = 0
    simp_rw [real_inner_smul_right, mul_assoc, mul_comm (traceWeight x t _) ⟪v, _⟫]
    rw [integral_const_mul, trace_identity h ht hx, mul_zero]
  exact hz ▸ hf.2

private lemma smooth_limit (hG : Integrable G) :
    ∀ᵐ x, Tendsto (fun a : ℝ => smooth G x a⁻¹) (𝓝[>] 0) (𝓝 (G x)) := by
  obtain ⟨B, hb⟩ := (kernel_compact d).exists_bound_of_continuous (kernel_smooth d).continuous
  let V := volume.real (ball (0 : E d) 1)
  have hv : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub
    hG.locallyIntegrable] with x hx
  apply tendsto_integral_smul_of_tendsto_average_norm_sub (B * V)
    (hx.comp (Besicovitch.tendsto_filterAt volume x))
    (Eventually.of_forall fun _ => hG.integrableOn)
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    simp only [weight, integral_const_mul]
    rw [integral_sub_right_eq_self (fun z => kernel (a⁻¹ • z)),
      Measure.integral_comp_inv_smul_of_nonneg _ _ ha.le, kernel_mass,
      finrank_euclideanSpace_fin, smul_eq_mul, mul_one, inv_pow, inv_mul_cancel₀ (pow_pos ha d).ne']
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a) y hy
    by_contra h
    rw [mem_closedBall, dist_eq_norm, not_le] at h
    have hs : 1 ≤ ‖a⁻¹ • (y - x)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ ha, mul_one]
      exact h.le
    exact hy (by simp [weight, kernel_zero hs])
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a) y
    rw [Measure.addHaar_real_closedBall _ _ ha.le, finrank_euclideanSpace_fin, abs_mul,
      abs_of_pos (by positivity : 0 < a⁻¹ ^ d), inv_pow]
    change _ ≤ B * V / (a ^ d * V)
    rw [mul_div_mul_right _ _ hv.ne', div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (by positivity)

private lemma smooth_eq (h : FrozenField r 0 (IdOp d) G) (ht : 0 < t) :
    ∀ᵐ x, ‖x‖ + t⁻¹ < r → G x = smooth G x t := by
  filter_upwards [smooth_limit h.1] with x hlim hx
  have hr : 0 < r - ‖x‖ := by linarith [inv_pos.mpr ht]
  have H : ∀ s ∈ Ioi (r - ‖x‖)⁻¹, HasDerivAt (smooth G x) 0 s := by
    intro s hs
    have hs' := (inv_pos.mpr hr).trans hs
    exact scale_constant h hs' (by linarith [(inv_lt_comm₀ hs' hr).mpr hs])
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT hr] with a ha
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs => (H s hs).differentiableAt.differentiableWithinAt) (fun s hs => (H s hs).deriv)
    ((inv_lt_comm₀ hr ht).mpr (by linarith)) ((inv_lt_inv₀ hr ha.1).mpr ha.2)

private lemma smooth_bound (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (G : E d → E d), Integrable G →
    ∀ t : ℝ, 0 < t → ∀ x, ‖smooth G x t - smooth G 0 t‖ ≤
      C * t ^ (d + 1) * ‖x‖ * ∫ y, ‖G y‖ := by
  obtain ⟨C, hC⟩ := ((kernel_compact d).fderiv ℝ).exists_bound_of_continuous
    ((kernel_smooth d).continuous_fderiv (by simp))
  let B := max 1 C
  refine ⟨B, lt_of_lt_of_le one_pos (le_max_left _ _), fun G hG t ht x => ?_⟩
  rw [smooth, smooth, ← integral_sub (smooth_integrable hG x t) (smooth_integrable hG 0 t),
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hG.norm.const_mul _)
  filter_upwards with y
  have e : ‖weight x t y - weight 0 t y‖ ≤ B * (t * ‖x‖) := by
    have hl := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (kernel_smooth d).differentiable (by simp) z)
      (fun z _ => (hC z).trans (le_max_right 1 C))
      (mem_univ (t • (y - 0))) (mem_univ (t • (y - x)))
    simpa [weight, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le, B] using hl
  rw [← sub_smul, ← mul_sub, norm_smul, norm_mul, Real.norm_of_nonneg (pow_pos ht d).le]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left e (pow_pos ht d).le).trans_eq (by ring)

private def pull (S : E d ≃L[ℝ] E d) (G : E d → E d) (y : E d) :=
  ((S : E d →L[ℝ] E d)†) (G (S y))

private lemma change_variables (S : E d ≃L[ℝ] E d) {L : ℝ} (hL : 0 < L)
    (hS : ‖(S.symm : E d →L[ℝ] E d)‖ ≤ L) :
    ∃ J : ℝ, 0 < J ∧ J ≤ L ^ d ∧
      (∀ f : E d → ℝ, (∫ y, f (S y)) = J * ∫ y, f y) ∧
      (∀ G : E d → E d, Integrable G → Integrable (fun y => G (S y))) ∧
      ∀ p : E d → Prop, (∀ᵐ y, p y) → ∀ᵐ y, p (S.symm y) := by
  have hdet := (LinearEquiv.isUnit_det' S.toLinearEquiv).ne_zero
  let J := |(LinearMap.det (S : E d →ₗ[ℝ] E d))⁻¹|
  have hj : 0 < J := abs_pos.mpr (inv_ne_zero hdet)
  have hm : Measure.map S volume = ENNReal.ofReal J • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have he : MeasurableEmbedding S := S.toHomeomorph.measurableEmbedding
  refine ⟨J, hj, ?_, ?_, ?_, ?_⟩
  · let U := closedBall (0 : E d) 1
    have hsub : S ⁻¹' U ⊆ closedBall 0 L := by
      intro y hy
      have hy' : ‖S y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
      rw [mem_closedBall_zero_iff]
      calc
        ‖y‖ = ‖S.symm (S y)‖ := by rw [S.symm_apply_apply]
        _ ≤ L * 1 := ((S.symm : E d →L[ℝ] E d).le_opNorm _).trans
          (mul_le_mul hS hy' (norm_nonneg _) hL.le)
        _ = L := mul_one _
    have hle := measureReal_mono (μ := volume) hsub measure_closedBall_lt_top.ne
    have hJ : volume.real (S ⁻¹' U) = J * volume.real U := by
      rw [measureReal_def, ← Measure.map_apply S.continuous.measurable
        (show MeasurableSet U from measurableSet_closedBall), hm, smul_apply,
        smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hj.le, measureReal_def]
    rw [hJ, show U = closedBall (0 : E d) 1 from rfl,
      Measure.addHaar_real_closedBall _ _ one_pos.le, Measure.addHaar_real_closedBall _ _ hL.le,
      finrank_euclideanSpace_fin, one_pow, one_mul] at hle
    exact le_of_mul_le_mul_right hle (ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne'
      measure_ball_lt_top.ne)
  · intro f
    rw [← he.integral_map f, hm, integral_smul_measure, ENNReal.toReal_ofReal hj.le, smul_eq_mul]
  · intro F hF
    apply he.integrable_map_iff.mp
    rw [hm]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  · intro p hp
    exact (Measure.LinearMap.quasiMeasurePreserving volume (S.symm : E d →ₗ[ℝ] E d)
      (LinearEquiv.isUnit_det' S.symm.toLinearEquiv).ne_zero).ae hp

private lemma test_comp (S : E d ≃L[ℝ] E d) {L : ℝ} (hL : 0 < L)
    (hs : ‖(S : E d →L[ℝ] E d)‖ ≤ L) {φ : E d → ℝ}
    (hφ : IsTestFunctionOn (ball 0 (r / L)) φ) :
    IsTestFunctionOn (ball 0 r) (φ ∘ S.symm) ∧
      ∀ y w, fderiv ℝ (φ ∘ S.symm) y w = fderiv ℝ φ (S.symm y) (S.symm w) := by
  have hsub : tsupport (φ ∘ S.symm) ⊆ S '' tsupport φ := by
    apply closure_minimal _ (hφ.2.1.image S.continuous).isClosed
    intro y hy
    exact ⟨S.symm y, subset_closure hy, S.apply_symm_apply _⟩
  refine ⟨⟨hφ.1.comp S.symm.contDiff, (hφ.2.1.image S.continuous).of_isClosed_subset
    (isClosed_tsupport _) hsub, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hsub hy
    have h := mem_ball_zero_iff.mp (hφ.2.2 hz)
    rw [mem_ball_zero_iff]
    exact ((S : E d →L[ℝ] E d).le_opNorm _).trans_lt
      ((mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans_lt
        (by rw [mul_comm]; exact (lt_div_iff₀ hL).mp h))
  · intro y w
    rw [(((hφ.1.differentiable (by simp)) (S.symm y)).hasFDerivAt.comp y
      S.symm.hasFDerivAt).fderiv]
    rfl

private lemma adjoint_undo (S : E d ≃L[ℝ] E d) (y : E d) :
    ((S.symm : E d →L[ℝ] E d)†) (((S : E d →L[ℝ] E d)†) y) = y := by
  apply ext_inner_left ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  simp

private lemma pull_field (S : E d ≃L[ℝ] E d) {L : ℝ} (hL : 0 < L)
    (hs : ‖(S : E d →L[ℝ] E d)‖ ≤ L) (hi : ‖(S.symm : E d →L[ℝ] E d)‖ ≤ L)
    (h : FrozenField r n ((S : E d →L[ℝ] E d).comp ((S : E d →L[ℝ] E d)†)) G) :
    FrozenField (r / L) (((S : E d →L[ℝ] E d)†) n) (IdOp d) (pull S G) ∧
    (∫ y, ‖pull S G y‖) ≤ L * L ^ d * ∫ y, ‖G y‖ := by
  obtain ⟨J, _, hJL, hj, hint, _⟩ := change_variables S hL hi
  let T := (S : E d →L[ℝ] E d)†
  have hg : Integrable (pull S G) := T.integrable_comp (hint G h.1)
  have hn : n ≠ 0 → T n ≠ 0 := fun hn he => hn (by
    rw [← adjoint_undo S n]; change ((S.symm : E d →L[ℝ] E d)†) (T n) = 0
    rw [he, map_zero])
  refine ⟨⟨hg, ?_, ?_, ?_⟩, ?_⟩
  · intro _ y hy
    rw [ContinuousLinearMap.adjoint_inner_left] at hy
    have hne : n ≠ 0 := by intro e; simp [e] at hy
    have hz : G (S y) = 0 := h.2.1 hne _ hy
    rw [pull, hz, map_zero]
  · intro φ hφ v w
    obtain ⟨hψ, hD⟩ := test_comp S hL hs hφ
    have eq (v w : E d) : (∫ y, ⟪v, pull S G y⟫ * fderiv ℝ φ y w) =
        J * ∫ y, ⟪S v, G y⟫ * fderiv ℝ (φ ∘ S.symm) y (S w) := by
      rw [← hj]
      simp only [pull, ContinuousLinearMap.adjoint_inner_right, hD,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    rw [eq, eq w v, h.2.2.1 _ hψ]
  · intro φ hφ hz
    obtain ⟨hψ, hD⟩ := test_comp S hL hs hφ
    have hf := h.2.2.2 _ hψ (fun hne y hy => hz (hn hne) _ (by
      rw [ContinuousLinearMap.adjoint_inner_left]; simpa using hy))
    have h0 := (hj (fun y => fderiv ℝ (φ ∘ S.symm) y (S (T (G y))))).trans
      (show J * (∫ y, fderiv ℝ (φ ∘ S.symm) y (S (T (G y)))) = 0 from by
        exact mul_eq_zero_of_right _ hf)
    simpa only [hD, ContinuousLinearEquiv.symm_apply_apply, IdOp,
      ContinuousLinearMap.id_apply, pull, T] using h0
  · calc
      _ ≤ ∫ y, L * ‖G (S y)‖ := by
        apply integral_mono hg.norm ((hint G h.1).norm.const_mul L)
        intro y
        exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((ContinuousLinearMap.adjoint.norm_map _).le.trans hs) (norm_nonneg _))
      _ = L * J * ∫ y, ‖G y‖ := by rw [integral_const_mul, hj (fun y => ‖G y‖), mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJL hL.le)
        (integral_nonneg fun _ => norm_nonneg _)

private def reflect (n : E d) := (ℝ ∙ n)ᗮ.reflection

private def oddField (n : E d) (G : E d → E d) (y : E d) :=
  G y - reflect n (G (reflect n y))

private lemma test_flux {φ : E d → ℝ} (hφ : IsTestFunctionOn (ball 0 r) φ)
    (hG : Integrable G) : Integrable (fun y => fderiv ℝ φ y (G y)) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have eq (y : E d) : fderiv ℝ φ y (G y) = ∑ i, ⟪b i, G y⟫ * fderiv ℝ φ y (b i) := by
    simpa only [map_sum, OrthonormalBasis.repr_apply_apply, map_smul, smul_eq_mul] using
      (congrArg (fderiv ℝ φ y) (b.sum_repr (G y))).symm
  simp_rw [eq]
  exact integrable_finsetSum _ fun i _ => test_pair hφ hG _ _

private lemma reflected_integrable (hG : Integrable G) (n : E d) :
    Integrable (fun y => reflect n (G (reflect n y))) :=
  ((reflect n).toContinuousLinearEquiv : E d →L[ℝ] E d).integrable_comp
    ((reflect n).measurePreserving.integrable_comp_of_integrable hG)

private lemma odd_field (h : FrozenField r n (IdOp d) G) :
    FrozenField r 0 (IdOp d) (oddField n G) ∧
    (∫ y, ‖oddField n G y‖) ≤ 2 * ∫ y, ‖G y‖ := by
  let R := reflect n
  let F := fun y => R (G (R y))
  have hi : Integrable F := reflected_integrable h.1 n
  have ho : Integrable (oddField n G) := h.1.sub hi
  have hchg := R.measurePreserving.integral_comp (G := ℝ) R.toHomeomorph.measurableEmbedding
  have htest (φ : E d → ℝ) (hφ : IsTestFunctionOn (ball 0 r) φ) :
      IsTestFunctionOn (ball 0 r) (φ ∘ R) ∧
      ∀ y w, fderiv ℝ (φ ∘ R) y w = fderiv ℝ φ (R y) (R w) := by
    have hR : ‖(R.toContinuousLinearEquiv : E d →L[ℝ] E d)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z
      change ‖R z‖ ≤ 1 * ‖z‖
      rw [R.norm_map, one_mul]
    exact test_comp R.toContinuousLinearEquiv (r := r) one_pos hR (φ := φ) (by simpa)
  refine ⟨⟨ho, by simp, ?_, ?_⟩, ?_⟩
  · intro φ hφ v w
    obtain ⟨hψ, hd⟩ := htest φ hφ
    have eq (v w : E d) : (∫ y, ⟪v, oddField n G y⟫ * fderiv ℝ φ y w) =
        (∫ y, ⟪v, G y⟫ * fderiv ℝ φ y w) - ∫ y, ⟪R v, G y⟫ * fderiv ℝ (φ ∘ R) y (R w) := by
      change (∫ y, ⟪v, G y - F y⟫ * fderiv ℝ φ y w) = _
      simp only [inner_sub_right, sub_mul]
      rw [integral_sub (test_pair hφ h.1 v w) (test_pair hφ hi v w),
        ← hchg (fun y => ⟪v, F y⟫ * fderiv ℝ φ y w)]
      simp_rw [hd]
      simp only [F, R, reflect, Submodule.reflection_reflection,
        LinearIsometryEquiv.inner_map_eq_flip, Submodule.reflection_symm]
    rw [eq, eq w v, h.2.2.1 _ hφ v w, h.2.2.1 _ hψ (R v) (R w)]
  · intro φ hφ _
    obtain ⟨hψ, hd⟩ := htest φ hφ
    have hdiff : IsTestFunctionOn (ball 0 r) (φ - φ ∘ R) :=
      ⟨hφ.1.sub hψ.1, hφ.2.1.sub hψ.2.1, (tsupport_sub _ _).trans
        (union_subset hφ.2.2 hψ.2.2)⟩
    have hz := h.2.2.2 _ hdiff (by
      intro _ y hy
      have hy' : R y = y := Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hy)
      simp [hy'])
    change (∫ y, fderiv ℝ φ y (G y - F y)) = 0
    simp only [map_sub]
    rw [integral_sub (test_flux hφ h.1) (test_flux hφ hi),
      ← hchg (fun y => fderiv ℝ φ y (F y))]
    have he (y : E d) : fderiv ℝ φ (R y) (F (R y)) = fderiv ℝ (φ ∘ R) y (G y) := by
      rw [hd]
      simp only [F, R, reflect, Submodule.reflection_reflection]
    simp_rw [he]
    rw [← integral_sub (test_flux hφ h.1) (test_flux hψ h.1)]
    convert hz using 1
    congr 1
    funext y
    rw [fderiv_sub (hφ.1.differentiable (by simp) y) (hψ.1.differentiable (by simp) y)]
    rfl
  · calc
      _ ≤ ∫ y, ‖G y‖ + ‖F y‖ := integral_mono ho.norm (h.1.norm.add hi.norm)
        (fun y => norm_sub_le _ _)
      _ = _ := by
        rw [integral_add h.1.norm hi.norm]
        simp only [F, R.norm_map]
        rw [hchg (fun y => ‖G y‖), two_mul]

private lemma odd_center (hG : Integrable G) (n : E d) (t : ℝ) :
    smooth (oddField n G) 0 t ∈ ℝ ∙ n := by
  let R := reflect n
  let T : E d →L[ℝ] E d := R.toContinuousLinearEquiv
  have h : T (smooth (oddField n G) 0 t) = -smooth (oddField n G) 0 t := by
    have hi : Integrable (oddField n G) := hG.sub (reflected_integrable hG n)
    have hint := smooth_integrable hi 0 t
    unfold smooth
    rw [← T.integral_comp_comm hint, ← integral_neg,
      ← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
        (fun y => T ((t ^ d * weight 0 t y) • oddField n G y))]
    congr 1
    funext y
    change R ((t ^ d * weight 0 t (R y)) • oddField n G (R y)) = _
    have hk : kernel (t • R y) = kernel (t • y) := by
      simp only [kernel, friedrichsMollifierAnyDim, norm_smul, LinearIsometryEquiv.norm_map]
    simp only [weight, sub_zero, hk]
    simp only [map_smul, oddField, R, reflect, map_sub, Submodule.reflection_reflection,
      ← smul_neg, neg_sub]
  apply (Submodule.reflection_eq_self_iff _).mp
  change (ℝ ∙ n)ᗮ.reflection _ = _ at h
  rw [Submodule.reflection_orthogonal_apply, neg_inj] at h
  exact h

private lemma isotropic_decay (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (G : E d → E d) (n : E d) (r : ℝ),
    0 < r → FrozenField r n (IdOp d) G → ∃ c : E d, (n ≠ 0 → c ∈ ℝ ∙ n) ∧
      ∀ᵐ x, ‖x‖ < r / 2 → (n = 0 ∨ 0 < ⟪n, x⟫) →
        ‖G x - c‖ ≤ C * (2 / r) ^ (d + 1) * ‖x‖ * ∫ y, ‖G y‖ := by
  obtain ⟨C, hC, hb⟩ := smooth_bound d
  refine ⟨2 * C, by positivity, fun G n r hr h => ?_⟩
  have ht : 0 < 2 / r := by positivity
  have hrad (x : E d) (hx : ‖x‖ < r / 2) : ‖x‖ + (2 / r)⁻¹ < r := by
    rw [inv_div]; linarith
  by_cases hn : n = 0
  · subst n
    refine ⟨smooth G 0 (2 / r), by simp, ?_⟩
    filter_upwards [smooth_eq h ht] with x he hx _
    rw [he (hrad x hx)]
    refine (hb G h.1 _ ht x).trans ?_
    have hp : 0 ≤ ∫ y, ‖G y‖ := integral_nonneg fun _ => norm_nonneg _
    gcongr; linarith
  · obtain ⟨ho, hi⟩ := odd_field h
    refine ⟨smooth (oddField n G) 0 (2 / r), fun _ => odd_center h.1 _ _, ?_⟩
    filter_upwards [smooth_eq ho ht] with x he hx hx'
    have hneg : ⟪n, reflect n x⟫ < 0 := by
      have hR : ⟪reflect n n, x⟫ = ⟪n, reflect n x⟫ := (reflect n).inner_map_eq_flip n x
      rw [← hR, reflect, Submodule.reflection_orthogonalComplement_singleton_eq_neg,
        inner_neg_left]
      exact neg_neg_of_pos (hx'.resolve_left hn)
    have e : oddField n G x = G x := by rw [oddField, h.2.1 hn _ hneg, map_zero, sub_zero]
    rw [← e, he (hrad x hx)]
    exact (hb _ ho.1 _ ht x).trans ((mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq
      (by ring))

private lemma transfer_decay {L C : ℝ} (hL : 0 < L) (hC : 0 < C)
    (hs : ∀ (G : E d → E d) (n : E d) (r : ℝ), 0 < r → FrozenField r n (IdOp d) G →
      ∃ c : E d, (n ≠ 0 → c ∈ ℝ ∙ n) ∧ ∀ᵐ x, ‖x‖ < r / 2 → (n = 0 ∨ 0 < ⟪n, x⟫) →
        ‖G x - c‖ ≤ C * (2 / r) ^ (d + 1) * ‖x‖ * ∫ y, ‖G y‖)
    (S : E d ≃L[ℝ] E d) (hS : ‖(S : E d →L[ℝ] E d)‖ ≤ L)
    (hi : ‖(S.symm : E d →L[ℝ] E d)‖ ≤ L) (hr : 0 < r)
    (h : FrozenField r n ((S : E d →L[ℝ] E d).comp ((S : E d →L[ℝ] E d)†)) G) :
    ∃ c : E d, (n ≠ 0 → c ∈ ℝ ∙ n) ∧ ∀ᵐ x, ‖x‖ < r / (2 * L ^ 2) →
      (n = 0 ∨ 0 < ⟪n, x⟫) → ‖G x - c‖ ≤
        (L ^ 3 * L ^ d * C * (2 * L) ^ (d + 1)) * (‖x‖ / r) * ((∫ y, ‖G y‖) / r ^ d) := by
  obtain ⟨hp, hb⟩ := pull_field S hL hS hi h
  let T := (S : E d →L[ℝ] E d)†
  let U := (S.symm : E d →L[ℝ] E d)†
  obtain ⟨c, hc, he⟩ := hs (pull S G) (T n) (r / L) (by positivity) hp
  have hu (z : E d) : U (T z) = z := adjoint_undo S z
  refine ⟨U c, ?_, ?_⟩
  · intro hn
    have hTn : T n ≠ 0 := fun hz => hn (by rw [← hu n, hz, map_zero])
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hc hTn)
    rw [← ha, map_smul, hu]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self n)
  · obtain ⟨_, _, _, _, _, hae⟩ := change_variables S hL hi
    filter_upwards [hae _ he] with x hx hx' hside
    have hnorm : ‖S.symm x‖ ≤ L * ‖x‖ := ((S.symm : E d →L[ℝ] E d).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    have hlt : ‖S.symm x‖ < r / L / 2 := hnorm.trans_lt (by
      have hm := (lt_div_iff₀ (by positivity : 0 < 2 * L ^ 2)).mp hx'
      field_simp
      linarith)
    have hside' : T n = 0 ∨ 0 < ⟪T n, S.symm x⟫ := by
      rcases hside with h0 | hpos
      · exact Or.inl (h0 ▸ map_zero T)
      · right
        unfold T
        rw [ContinuousLinearMap.adjoint_inner_left]
        simpa using hpos
    have hU : ‖U‖ ≤ L := (ContinuousLinearMap.adjoint.norm_map _).le.trans hi
    have hnonneg : 0 ≤ ∫ y, ‖pull S G y‖ := integral_nonneg fun _ => norm_nonneg _
    calc
      ‖G x - U c‖ = ‖U (pull S G (S.symm x) - c)‖ := by
        rw [map_sub, pull, S.apply_symm_apply]; rw [show U (T (G x)) = _ from hu _]
      _ ≤ L * ‖pull S G (S.symm x) - c‖ := (U.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
      _ ≤ L * (C * (2 / (r / L)) ^ (d + 1) * ‖S.symm x‖ * ∫ y, ‖pull S G y‖) :=
        mul_le_mul_of_nonneg_left (hx hlt hside') hL.le
      _ ≤ L * (C * (2 / (r / L)) ^ (d + 1) * (L * ‖x‖) *
          (L * L ^ d * ∫ y, ‖G y‖)) := by gcongr
      _ = _ := by rw [div_div_eq_mul_div, div_pow, pow_succ r]; ring

/-- Uniform pointwise decay of gradient oscillation in balls and flat half-balls. For an
integrable `FrozenField` of radius `r > 0` with coefficient `S S†`, where the operator norms
of `S` and its inverse are at most `L > 0`, the error from some constant is bounded almost
everywhere for `‖x‖ < r / (2 L²)` by `C (‖x‖ / r) r⁻ᵈ ∫ ‖G‖`. For `n ≠ 0` this holds on
the positive side and the constant is normal. The constant `C` depends only on `d` and `L`. -/
public theorem frozen_decay (d : ℕ) {L : ℝ} (hL : 0 < L) : ∃ C : ℝ, 0 < C ∧
    ∀ (S : E d ≃L[ℝ] E d), ‖(S : E d →L[ℝ] E d)‖ ≤ L → ‖(S.symm : E d →L[ℝ] E d)‖ ≤ L →
    ∀ (G : E d → E d) (n : E d) (r : ℝ), 0 < r →
      FrozenField r n ((S : E d →L[ℝ] E d).comp ((S : E d →L[ℝ] E d)†)) G →
      ∃ c : E d, (n ≠ 0 → c ∈ ℝ ∙ n) ∧ ∀ᵐ x, ‖x‖ < r / (2 * L ^ 2) →
        (n = 0 ∨ 0 < ⟪n, x⟫) → ‖G x - c‖ ≤ C * (‖x‖ / r) * ((∫ y, ‖G y‖) / r ^ d) := by
  obtain ⟨C, hC, hs⟩ := isotropic_decay d
  exact ⟨L ^ 3 * L ^ d * C * (2 * L) ^ (d + 1), by positivity,
    fun S hS hi _ _ _ hr h => transfer_decay hL hC hs S hS hi hr h⟩

/-- The ball about zero of radius `r` if `n = 0`, and its intersection with the positive
open half-space of normal `n` otherwise. -/
@[expose] public def patch (n : E d) (r : ℝ) : Set (E d) :=
  {x | ‖x‖ < r ∧ (n = 0 ∨ 0 < ⟪n, x⟫)}

private lemma patch_measurable (n : E d) (r : ℝ) : MeasurableSet (patch n r) := by
  have hs : IsOpen {x : E d | n = 0 ∨ 0 < ⟪n, x⟫} := by
    by_cases h : n = 0
    · simp [h]
    · simp only [h, false_or]
      exact isOpen_lt continuous_const (innerSL ℝ n).continuous
  exact ((isOpen_lt continuous_norm continuous_const).inter hs).measurableSet

private lemma patch_subset (n : E d) (r : ℝ) : patch n r ⊆ closedBall 0 r :=
  fun _ hx => mem_closedBall_zero_iff.mpr hx.1.le

private lemma scaled_integral_bound (hr : 0 < r) {s : Set (E d)} (hs : s ⊆ closedBall 0 r)
    (hf : IntegrableOn G s) (hq : IntegrableOn (fun y => ‖G y‖ ^ 2) s) :
    (∫ y in s, ‖G y‖) / r ^ d ≤ volume.real (ball (0 : E d) 1) * √(⨍ y in s, ‖G y‖ ^ 2) := by
  have ht : volume s ≠ ⊤ := (measure_mono hs).trans_lt measure_closedBall_lt_top |>.ne
  by_cases hz : volume s = 0
  · rw [setIntegral_measure_zero _ hz, zero_div]
    positivity
  have he : (⨍ y in s, ‖G y‖) ≤ √(⨍ y in s, ‖G y‖ ^ 2) := by
    apply (Real.le_sqrt (average_nonneg fun _ => norm_nonneg _) (average_nonneg fun _ =>
      sq_nonneg _)).mpr
    exact (convexOn_pow 2).map_set_average_le (by fun_prop) isClosed_Ici hz ht
      (Eventually.of_forall fun y => norm_nonneg (G y)) hf.norm hq
  have hm := measureReal_mono (μ := volume) hs measure_closedBall_lt_top.ne
  rw [Measure.addHaar_real_closedBall _ _ hr.le, finrank_euclideanSpace_fin] at hm
  rw [div_le_iff₀ (pow_pos hr d), ← measure_smul_setAverage _ ht, smul_eq_mul]
  exact (mul_le_mul hm he (average_nonneg fun _ => norm_nonneg _)
    (by positivity)).trans_eq (by ring)

private lemma rms_le {s : Set (E d)} (hs : MeasurableSet s) (ht : volume s ≠ ⊤)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ᵐ y, y ∈ s → ‖G y‖ ≤ B) :
    √(⨍ y in s, ‖G y‖ ^ 2) ≤ B := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨hB, ?_⟩
  rw [setAverage_eq, smul_eq_mul]
  by_cases hz : volume.real s = 0
  · simp [hz, sq_nonneg]
  rw [inv_mul_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))]
  have : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  rw [← smul_eq_mul, ← setIntegral_const]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_const _)
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hs] with y he hy
  exact pow_le_pow_left₀ (norm_nonneg _) (he hy) 2

/-- Root-mean-square oscillation decay for a frozen gradient. Let `S` and its inverse have
operator norm at most `L > 0`. On the radius `r > 0` patch assume the residual `G - a` is
square integrable and, extended by zero, satisfies `FrozenField` for `S S†`. In a half-ball
`a` must be normal. A single new constant, also normal in the half-ball, bounds the RMS error
at every relative radius `0 < θ < min 1 (1 / (2 L²))` by `C θ` times the original RMS error, where
`C` depends only on `d` and `L`. -/
public theorem frozen_rms (d : ℕ) {L : ℝ} (hL : 0 < L) : ∃ C : ℝ, 0 < C ∧
    ∀ (S : E d ≃L[ℝ] E d), ‖(S : E d →L[ℝ] E d)‖ ≤ L → ‖(S.symm : E d →L[ℝ] E d)‖ ≤ L →
    ∀ (G : E d → E d) (n a : E d) (r : ℝ), 0 < r → (n ≠ 0 → a ∈ ℝ ∙ n) →
      IntegrableOn (fun y => ‖G y - a‖ ^ 2) (patch n r) →
      FrozenField r n ((S : E d →L[ℝ] E d).comp ((S : E d →L[ℝ] E d)†))
        ((patch n r).indicator fun y => G y - a) →
      ∃ b : E d, (n ≠ 0 → b ∈ ℝ ∙ n) ∧ ∀ θ ∈ Ioo 0 (min 1 (1 / (2 * L ^ 2))),
        √(⨍ y in patch n (θ * r), ‖G y - b‖ ^ 2) ≤ C * θ * √(⨍ y in patch n r, ‖G y - a‖ ^ 2) := by
  obtain ⟨C, hC, hc⟩ := frozen_decay d hL
  let V := volume.real (ball (0 : E d) 1)
  have hv : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨C * V, by positivity, fun S hs hi G n a r hr ha hq h => ?_⟩
  obtain ⟨c, hcn, he⟩ := hc S hs hi _ _ _ hr h
  have hm := patch_measurable n r
  have hb := scaled_integral_bound (G := fun y => G y - a) hr (patch_subset n r)
    ((integrable_indicator_iff hm).mp h.1) hq
  refine ⟨a + c, fun hn => Submodule.add_mem _ (ha hn) (hcn hn), fun θ hθ => ?_⟩
  have ht : 0 < θ := hθ.1
  apply rms_le (G := fun y => G y - (a + c)) (patch_measurable _ _)
    ((measure_mono (patch_subset _ _)).trans_lt measure_closedBall_lt_top).ne (by positivity)
  filter_upwards [he] with y hy hy'
  have hsmall : ‖y‖ / r < θ := (div_lt_iff₀ hr).mpr hy'.1
  have hrad : ‖y‖ < r / (2 * L ^ 2) := by
    have ht' := (div_lt_iff₀ hr).mp (hsmall.trans (lt_min_iff.mp hθ.2).2)
    rwa [one_div, inv_mul_eq_div] at ht'
  have hyin : y ∈ patch n r := ⟨(div_lt_one hr).mp
    (hsmall.trans (lt_min_iff.mp hθ.2).1), hy'.2⟩
  specialize hy hrad hy'.2
  simp only [indicator_of_mem hyin, norm_indicator_eq_indicator_norm, integral_indicator hm] at hy
  rw [← sub_sub]
  exact hy.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hsmall.le hC.le) hb
    (by positivity) (by positivity)).trans_eq (by unfold V; ring))

end MathlibExt.Analysis.PDE.DirichletRegularity.Frozen

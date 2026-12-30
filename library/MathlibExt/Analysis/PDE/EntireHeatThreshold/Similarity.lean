/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.EntireHeatThreshold.Doubling
public import MathlibExt.Analysis.PDE.HeatKernel
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian energy of a backward similarity profile

The time-one heat kernel makes the spatial drift symmetric. In differentiating the
quadratic part of the energy, we first use this symmetry at two distinct times. The
difference quotient then needs just the first time derivative of the profile.
-/

noncomputable section

open Filter Topology Metric Set MeasureTheory Laplacian InnerProductSpace
open MathlibExt.Analysis.PDE.HeatKernel
open scoped RealInnerProductSpace ENNReal

namespace MathlibExt.Analysis.PDE.EntireHeatThreshold

variable {N : ℕ} {b p α : ℝ}
local notation "X" => EuclideanSpace ℝ (Fin N)
local notation "Z" => EuclideanSpace ℝ (Fin N) × ℝ

private def gaussian (N : ℕ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  volume.withDensity (fun x => ENNReal.ofReal (heatKernel _ 1 x))

private lemma kernel_cont : Continuous (heatKernel X 1) := by
  unfold heatKernel
  fun_prop

private lemma gauss_int (f : X → ℝ) :
    (∫ x, f x ∂gaussian N) = ∫ x, heatKernel X 1 x * f x := by
  unfold gaussian
  rw [integral_withDensity_eq_integral_toReal_smul kernel_cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (heatKernel_pos zero_lt_one _).le, smul_eq_mul]

private lemma gauss_integrable (f : X → ℝ) :
    Integrable f (gaussian N) ↔ Integrable (fun x => heatKernel X 1 x * f x) := by
  unfold gaussian
  rw [integrable_withDensity_iff_integrable_smul' kernel_cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (heatKernel_pos zero_lt_one _).le, smul_eq_mul]

private instance gaussianProb (N : ℕ) : IsProbabilityMeasure (gaussian N) := by
  constructor
  unfold gaussian
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel zero_lt_one)
      (Eventually.of_forall fun _ => (heatKernel_pos zero_lt_one _).le),
    integral_heatKernel zero_lt_one, ENNReal.ofReal_one]

private def envelope (x : X) := 1 + ‖x‖

private lemma int_envelope : Integrable (fun x : X => envelope x ^ 2) (gaussian N) := by
  rw [gauss_integrable]
  let c := fun t : ℝ => (4 * Real.pi * t) ^ (-(Module.finrank ℝ X : ℝ) / 2)
  have hc (t : ℝ) (ht : 0 < t) : 0 < c t := by unfold c; positivity
  have hi : Integrable (fun x : X => Real.exp (-‖x‖ ^ 2 / (4 * 2))) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (hc 2 (by norm_num)).ne') _).mp
      (integrable_heatKernel (by norm_num : (0 : ℝ) < 2))
  have hcont : Continuous (fun x : X => envelope x ^ 2) := by unfold envelope; fun_prop
  refine (hi.const_mul (c 1 * 16)).mono' (kernel_cont.mul hcont).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos zero_lt_one x).le (sq_nonneg _))]
  have ht : envelope x ^ 2 ≤ 16 * Real.exp (‖x‖ ^ 2 / 8) := by
    unfold envelope
    nlinarith [Real.add_one_le_exp (‖x‖ ^ 2 / 8), sq_nonneg (‖x‖ - 1)]
  apply (mul_le_mul_of_nonneg_left ht (heatKernel_pos zero_lt_one x).le).trans
  change c 1 * Real.exp (-‖x‖ ^ 2 / (4 * 1)) * _ ≤ _
  rw [mul_mul_mul_comm, ← Real.exp_add, show -‖x‖ ^ 2 / (4 * 1) + ‖x‖ ^ 2 / 8 =
    -‖x‖ ^ 2 / (4 * 2) by ring]

private lemma int_bound {f : X → ℝ} {C : ℝ} (hf : Continuous f) (hC : 0 ≤ C)
    (h : ∀ x, ‖f x‖ ≤ C * envelope x) : Integrable f (gaussian N) := by
  refine (int_envelope.const_mul C).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  exact (h x).trans (mul_le_mul_of_nonneg_left (by unfold envelope; nlinarith [norm_nonneg x]) hC)

private lemma kernel_direction (x e : X) :
    fderiv ℝ (heatKernel X 1) x e = heatKernel X 1 x * (-⟪x, e⟫ / 2) := by
  let c := (4 * Real.pi * 1) ^ (-(Module.finrank ℝ X : ℝ) / 2)
  have h := ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg.mul_const
    ((4 * 1 : ℝ)⁻¹)).exp).const_mul c).fderiv
  have he : heatKernel X 1 = fun y => c * Real.exp (-‖y‖ ^ 2 * (4 * 1 : ℝ)⁻¹) := by
    ext y; simp [c, heatKernel, div_eq_mul_inv]
  simp only [Pi.neg_apply] at h
  rw [he, h]
  simp only [smul_apply, smul_eq_mul, neg_apply, two_smul, add_apply, innerSL_apply_apply]
  ring

private structure Slice (f : X → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  bounded : ∃ C > (0 : ℝ), ∀ x, ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C ∧
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C

private def slopeAt (g : X → ℝ) (e x : X) : ℝ := fderiv ℝ g x e

private def driftDir (g : X → ℝ) (e x : X) : ℝ :=
  ⟪x, e⟫ / 2 * slopeAt g e x - fderiv ℝ (slopeAt g e) x e

variable {f g : EuclideanSpace ℝ (Fin N) → ℝ}

private lemma Slice.slope_deriv (h : Slice g) (x e : X) :
    fderiv ℝ (slopeAt g e) x e = fderiv ℝ (fderiv ℝ g) x e e := by
  have hd := (h.smooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  unfold slopeAt
  rw [fderiv_clm_apply hd (differentiableAt_const e)]
  simp

private lemma Slice.entry (h : Slice g) (e : X) (he : ‖e‖ = 1) :
    ContDiff ℝ 1 (slopeAt g e) ∧ Integrable (driftDir g e) (gaussian N) ∧
      ∃ C : ℝ, ∀ x, ‖slopeAt g e x‖ ≤ C := by
  have hs : ContDiff ℝ 1 (slopeAt g e) :=
    (h.smooth.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  obtain ⟨C, hC, hb⟩ := h.bounded
  have h₁ (x : X) : ‖slopeAt g e x‖ ≤ C :=
    ((fderiv ℝ g x).le_opNorm e).trans (by rw [he, mul_one]; exact (hb x).2.1)
  refine ⟨hs, int_bound ?_ hC.le ?_, C, h₁⟩
  · unfold driftDir
    exact (((continuous_id.inner continuous_const).div_const _).mul hs.continuous).sub
      ((hs.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  intro x
  have h₂ : ‖fderiv ℝ (slopeAt g e) x e‖ ≤ C := by
    rw [h.slope_deriv]
    apply ((fderiv ℝ (fderiv ℝ g) x e).le_opNorm e).trans
    rw [he, mul_one]
    exact ((fderiv ℝ (fderiv ℝ g) x).le_opNorm e).trans (by rw [he, mul_one]; exact (hb x).2.2)
  have h₃ : ‖⟪x, e⟫ / 2‖ ≤ ‖x‖ := by
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hi := abs_real_inner_le_norm x e
    rw [he, mul_one] at hi
    linarith [norm_nonneg x]
  unfold driftDir
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add (mul_le_mul h₃ (h₁ x) (norm_nonneg _) (norm_nonneg _)) h₂).trans
    (by unfold envelope; exact le_of_eq (by ring))

private lemma Slice.weighted (h : Slice f) {g : X → ℝ} (hg : Integrable g (gaussian N)) :
    Integrable (fun x => f x * g x) (gaussian N) := by
  obtain ⟨C, _, hC⟩ := h.bounded
  exact hg.bdd_mul h.smooth.continuous.aestronglyMeasurable (Eventually.of_forall fun x => (hC x).1)

private lemma by_parts (hf : Slice f) (hg : Slice g) (e : X) (he : ‖e‖ = 1) :
    (∫ x, f x * driftDir g e x ∂gaussian N) =
      ∫ x, slopeAt f e x * slopeAt g e x ∂gaussian N := by
  obtain ⟨h₁, _, C, hC⟩ := hf.entry e he
  obtain ⟨h₂, hd, D, hD⟩ := hg.entry e he
  let G := heatKernel X 1
  let k := fun x => G x * slopeAt g e x
  have hk : Differentiable ℝ G := by
    unfold G heatKernel
    have h : ContDiff ℝ 1 (fun x : X => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
    exact (contDiff_const.mul (h.neg.div_const (4 * 1)).exp).differentiable one_ne_zero
  have hkd : Differentiable ℝ k := hk.mul (h₂.differentiable one_ne_zero)
  have eq (x) : f x * fderiv ℝ k x e = -(G x * (f x * driftDir g e x)) := by
    unfold k
    rw [fderiv_fun_mul (hk x) (h₂.differentiable one_ne_zero x), add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, show fderiv ℝ G x e = _ from kernel_direction x e]
    unfold G driftDir
    ring
  have eq' (x) : fderiv ℝ f x e * k x = G x * (slopeAt f e x * slopeAt g e x) := by
    unfold k slopeAt; ring
  have ig : Integrable (slopeAt g e) (gaussian N) :=
    (integrable_const D).mono' h₂.continuous.aestronglyMeasurable (Eventually.of_forall hD)
  have i₁ : Integrable (fun x => fderiv ℝ f x e * k x) := by
    simp_rw [eq']
    exact (gauss_integrable _).mp (ig.bdd_mul h₁.continuous.aestronglyMeasurable
      (Eventually.of_forall hC))
  have i₂ : Integrable (fun x => f x * fderiv ℝ k x e) := by
    simp_rw [eq]
    exact ((gauss_integrable _).mp (hf.weighted hd)).neg
  have i₃ : Integrable (fun x => f x * k x) := by
    have aux (x) : f x * k x = G x * (f x * slopeAt g e x) := by unfold k; ring
    simp_rw [aux]
    exact (gauss_integrable _).mp (hf.weighted ig)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i₁ i₂ i₃
    (fun x _ => hf.smooth.differentiable (by norm_num) x) (fun x _ => hkd x)
  simp_rw [eq, eq', integral_neg, neg_inj] at h
  rwa [gauss_int, gauss_int]

private lemma drift_sum (hg : Slice g) (x : X) :
    ∑ i : Fin N, driftDir g (EuclideanSpace.basisFun (Fin N) ℝ i) x =
      fderiv ℝ g x x / 2 - Δ g x := by
  let E := EuclideanSpace.basisFun (Fin N) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ E]
  simp only [driftDir, hg.slope_deriv, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Finset.sum_sub_distrib]
  congr 1
  have h := congrArg (fderiv ℝ g x) (E.sum_repr' x)
  rw [map_sum] at h
  rw [← h, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, real_inner_comm x]
  unfold E slopeAt
  ring

private def pairing (b : ℝ) (f g : X → ℝ) : ℝ :=
  b * (∫ x, f x * g x ∂gaussian N) + ∑ i : Fin N,
    ∫ x, slopeAt f (EuclideanSpace.basisFun (Fin N) ℝ i) x *
      slopeAt g (EuclideanSpace.basisFun (Fin N) ℝ i) x ∂gaussian N

private lemma pairing_eq (b : ℝ) (hf : Slice f) (hg : Slice g) :
    (∫ x, f x * (b * g x + (fderiv ℝ g x x / 2 - Δ g x)) ∂gaussian N) =
      pairing b f g := by
  let E := EuclideanSpace.basisFun (Fin N) ℝ
  have hsum (i : Fin N) (_ : i ∈ Finset.univ) :
      Integrable (fun x => f x * driftDir g (E i) x) (gaussian N) :=
    hf.weighted (hg.entry _ (E.norm_eq_one i)).2.1
  have hfg : Integrable (fun x => f x * g x) (gaussian N) := by
    obtain ⟨C, _, hC⟩ := hg.bounded
    exact hf.weighted ((integrable_const C).mono' hg.smooth.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => (hC x).1))
  have eq (x : X) : f x * (b * g x + (fderiv ℝ g x x / 2 - Δ g x)) =
      b * (f x * g x) + ∑ i, f x * driftDir g (E i) x := by
    rw [← Finset.mul_sum, drift_sum hg]
    ring
  simp_rw [eq]
  rw [integral_add (hfg.const_mul b) (integrable_finsetSum _ hsum), integral_const_mul,
    integral_finsetSum _ hsum, pairing]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by_parts hf hg _ (E.norm_eq_one i))

/-! ## The equation for the profile -/

variable {u w : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

private def value (w : Z → ℝ) (s : ℝ) (x : X) := w (x, s)
private def rate (w : Z → ℝ) (s : ℝ) (x : X) := deriv (fun t => w (x, t)) s
private def residual (p : ℝ) (w : Z → ℝ) (s : ℝ) (x : X) := value w s x ^ p - rate w s x

private structure Flow (b p : ℝ) (w : Z → ℝ) : Prop where
  hb : 0 < b
  hp : 1 < p
  smooth : ContDiff ℝ 1 w
  nn : ∀ z, 0 ≤ w z
  slice : ∀ t, Slice (value w t)
  equation : ∀ s x, residual p w s x = b * value w s x +
    (fderiv ℝ (value w s) x x / 2 - Δ (value w s) x)
  control : ∀ a, ∃ C > (0 : ℝ), ∀ s ≥ a, ∀ x, value w s x ≤ C ∧
    value w s x ^ p ≤ C ∧ ‖rate w s x‖ ≤ C * envelope x
  small : ∀ᶠ s in atTop, ∀ x, value w s x ≤ 1

private def lengthAt (s : ℝ) := Real.exp (-s / 2)
private def pointAt (k s : ℝ) (x : X) : Z := (lengthAt s • x, k - lengthAt s ^ 2)

private lemma length_deriv (s : ℝ) : HasDerivAt lengthAt (-lengthAt s / 2) s := by
  unfold lengthAt
  convert (((hasDerivAt_id' s).neg.div_const 2).exp) using 1
  simp only [Pi.neg_apply]
  ring

private lemma time_line (h : ContDiff ℝ 1 w) (x : X) (t : ℝ) :
    rate w t x = fderiv ℝ w (x, t) (0, 1) := by
  have hline : HasDerivAt (fun s : ℝ => (x, s)) ((0, 1) : Z) t :=
    HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id' t)
  exact ((h.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t hline).deriv

private lemma space_line (h : ContDiff ℝ 1 w) (x : X) (t : ℝ) (y : X) :
    fderiv ℝ (value w t) x y = fderiv ℝ w (x, t) (y, 0) := by
  have hd : HasFDerivAt (value w t) ((fderiv ℝ w (x, t)).comp
      (ContinuousLinearMap.inl ℝ X ℝ)) x :=
    (h.differentiable one_ne_zero (x, t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
  rw [hd.fderiv]
  rfl

private lemma profile_spatial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Z → F) (s k c : ℝ) :
    fderiv ℝ (fun x => c • v (pointAt k s x)) =
      fun x => (c * lengthAt s) • spatial v (pointAt k s x) := by
  let g := fun y => v (y, k - lengthAt s ^ 2)
  change fderiv ℝ (c • (fun x => g (lengthAt s • x))) = _
  rw [fderiv_const_smul_field]
  funext x
  rw [Pi.smul_apply, fderiv_comp_smul, smul_smul]
  rfl

private lemma profile_second (u : Z → ℝ) (s k α : ℝ) (x : X) :
    fderiv ℝ (fderiv ℝ (value (profile α u k) s)) x =
      (lengthAt s ^ α * lengthAt s ^ 2) • spatial (spatial u) (pointAt k s x) := by
  change fderiv ℝ (fderiv ℝ (fun y => lengthAt s ^ α • u (pointAt k s y))) x = _
  rw [profile_spatial, profile_spatial (spatial u) s k, mul_assoc, ← sq]

private lemma profile_time (hu : Solution p u) (α k s : ℝ) (x : X) :
    rate (profile α u k) s x = lengthAt s ^ α *
      (fderiv ℝ u (pointAt k s x) ((-lengthAt s / 2) • x, lengthAt s ^ 2) -
        α / 2 * u (pointAt k s x)) := by
  have hl : 0 < lengthAt s := Real.exp_pos _
  have hd := length_deriv s
  have ht : HasDerivAt (fun t => k - lengthAt t ^ 2) (lengthAt s ^ 2) s := by
    convert (hd.pow 2).const_sub k using 1
    norm_num
    ring
  have hz : HasDerivAt (fun t => pointAt k t x)
      ((-lengthAt s / 2) • x, lengthAt s ^ 2) s :=
    HasDerivAt.prodMk (hd.smul_const x) ht
  have hg := (hu.smooth.differentiable one_ne_zero (pointAt k s x)).hasFDerivAt.comp_hasDerivAt s hz
  have ha := hd.rpow_const (p := α) (Or.inl hl.ne')
  have h := (ha.mul hg).deriv
  rw [Real.rpow_sub_one hl.ne'] at h
  refine h.trans ?_
  dsimp only [Function.comp_apply]
  field_simp
  ring

private lemma profile_equation (hu : Solution p u) (ha : α * (p - 1) = 2)
    (k s : ℝ) (x : X) :
    residual p (profile α u k) s x = α / 2 * value (profile α u k) s x +
      (fderiv ℝ (value (profile α u k) s) x x / 2 - Δ (value (profile α u k) s) x) := by
  let a := lengthAt s
  let y := a • x
  let t := k - a ^ 2
  have hapos : 0 < a := Real.exp_pos _
  let W := value (profile α u k) s
  have hx : fderiv ℝ W x x = a ^ α * a * fderiv ℝ u (y, t) (x, 0) := by
    change fderiv ℝ (fun z => a ^ α • u (pointAt k s z)) x x = _
    rw [profile_spatial, smul_apply, smul_eq_mul, ← space_line hu.smooth]
    rfl
  have hlap : Δ W x = a ^ α * a ^ 2 * Δ (value u t) y := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      laplacian_eq_iteratedFDeriv_stdOrthonormalBasis (value u t), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, profile_second,
      smul_apply, smul_apply, smul_eq_mul]
    rfl
  have hp : W x ^ p = a ^ α * a ^ 2 * u (y, t) ^ p := by
    change (a ^ α * u (y, t)) ^ p = _
    rw [Real.mul_rpow (by positivity) (hu.nonneg _), ← Real.rpow_mul hapos.le,
      show α * p = α + 2 by linarith, Real.rpow_add hapos, Real.rpow_two]
  have he : u (y, t) ^ p = fderiv ℝ u (y, t) (0, 1) - Δ (value u t) y := by
    rw [← time_line hu.smooth]
    exact (hu.equation (y, t)).symm
  let L := fderiv ℝ u (y, t)
  have hdir : L ((-a / 2) • x, a ^ 2) = -a / 2 * L (x, 0) + a ^ 2 * L (0, 1) := by
    rw [show ((-a / 2) • x, a ^ 2) = (-a / 2) • ((x, 0) : Z) + a ^ 2 • ((0, 1) : Z) by
      ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change W x ^ p - rate (profile α u k) s x = α / 2 * W x + (fderiv ℝ W x x / 2 - Δ W x)
  rw [hp, he, hx, hlap, profile_time hu]
  change a ^ α * a ^ 2 * (L (0, 1) - Δ (value u t) y) -
    a ^ α * (L ((-a / 2) • x, a ^ 2) - α / 2 * u (y, t)) =
    α / 2 * (a ^ α * u (y, t)) + (a ^ α * a * L (x, 0) / 2 - a ^ α * a ^ 2 * Δ (value u t) y)
  rw [hdir]
  ring

private lemma profile_slice (hu : Solution p u) {C : ℝ} (hc : 0 < C)
    (hb : ∀ z, u z ≤ C ∧ ‖fderiv ℝ u z‖ ≤ C ∧ ‖spatial (spatial u) z‖ ≤ C)
    (α k s : ℝ) : Slice (value (profile α u k) s) := by
  let a := lengthAt s
  have ha : 0 < a := Real.exp_pos _
  have h₁ : 0 < a ^ α := Real.rpow_pos_of_pos ha _
  constructor
  · change ContDiff ℝ 2 (fun y : X => a ^ α * u (a • y, k - a ^ 2))
    exact (contDiff_const (c := a ^ α)).mul ((hu.twice (k - a ^ 2)).comp
      (contDiff_id.const_smul a))
  refine ⟨a ^ α * C + a ^ α * a * C + a ^ α * a ^ 2 * C, by positivity, ?_⟩
  intro x
  let z := pointAt k s x
  obtain ⟨h, hg, hh⟩ := hb z
  have hsp : ‖spatial u z‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hc.le
    intro y hy
    change ‖fderiv ℝ (value u z.2) z.1 y‖ ≤ C
    rw [space_line hu.smooth]
    exact ((fderiv ℝ u z).le_opNorm (y, 0)).trans (by simpa [Prod.norm_def, hy] using hg)
  refine ⟨?_, ?_, ?_⟩
  · change ‖a ^ α * u z‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg h₁.le (hu.nonneg _))]
    apply (mul_le_mul_of_nonneg_left h h₁.le).trans
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · change ‖fderiv ℝ (fun y => a ^ α • u (pointAt k s y)) x‖ ≤ _
    rw [profile_spatial u s k, norm_smul]
    change ‖a ^ α * a‖ * ‖spatial u z‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ a ^ α * a)]
    exact (mul_le_mul_of_nonneg_left hsp (by positivity : 0 ≤ a ^ α * a)).trans
      ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  · rw [profile_second]
    apply (norm_smul_le (a ^ α * a ^ 2) (spatial (spatial u) z)).trans
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ a ^ α * a ^ 2)]
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ a ^ α * a ^ 2)).trans
      (le_add_of_nonneg_left (by positivity))

private lemma profile_control (hu : Solution p u) (hp : 1 < p) (ha : 0 < α) {C : ℝ}
    (hc : 0 < C) (hb : ∀ z, u z ≤ C ∧ ‖fderiv ℝ u z‖ ≤ C ∧ ‖spatial (spatial u) z‖ ≤ C)
    (k a : ℝ) : ∃ D > (0 : ℝ), ∀ s ≥ a, ∀ x, value (profile α u k) s x ≤ D ∧
      value (profile α u k) s x ^ p ≤ D ∧ ‖rate (profile α u k) s x‖ ≤ D * envelope x := by
  let A := lengthAt a
  have hA : 0 < A := Real.exp_pos _
  let D := A ^ α * C
  have hD : 0 < D := by unfold D; positivity
  let B := A + A ^ 2 + α
  have hB : 0 < B := by unfold B; positivity
  refine ⟨D + D ^ p + D * B, by positivity, ?_⟩
  intro s hs x
  let d := lengthAt s
  have hd : 0 < d := Real.exp_pos _
  have hle : d ≤ A := Real.exp_le_exp.mpr (by linarith)
  have hr := Real.rpow_le_rpow hd.le hle ha.le
  let z := pointAt k s x
  have hv : value (profile α u k) s x ≤ D :=
    mul_le_mul hr (hb z).1 (hu.nonneg _) (by positivity)
  have hn : 0 ≤ value (profile α u k) s x :=
    mul_nonneg (Real.rpow_nonneg hd.le _) (hu.nonneg z)
  refine ⟨hv.trans (by linarith [show 0 < D ^ p by positivity, mul_pos hD hB]),
    (Real.rpow_le_rpow hn hv (by linarith : 0 ≤ p)).trans (by linarith [mul_pos hD hB]), ?_⟩
  let v : Z := ((-d / 2) • x, d ^ 2)
  have hdir : ‖v‖ ≤ (A + A ^ 2) * envelope x := by
    unfold v envelope
    rw [Prod.norm_def, norm_smul, norm_div, norm_neg, Real.norm_of_nonneg hd.le,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), Real.norm_of_nonneg (sq_nonneg d)]
    apply max_le
    · nlinarith [norm_nonneg x, mul_nonneg (sq_nonneg A) (norm_nonneg x),
        mul_le_mul_of_nonneg_right hle (norm_nonneg x), mul_nonneg hA.le (norm_nonneg x)]
    · nlinarith [sq_le_sq₀ hd.le hA.le |>.mpr hle,
        mul_nonneg (by positivity : 0 ≤ A + A ^ 2) (norm_nonneg x)]
  rw [profile_time hu, norm_mul]
  change ‖d ^ α‖ * ‖fderiv ℝ u z v - α / 2 * u z‖ ≤ _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hd.le α)]
  have hu' : ‖α / 2 * u z‖ ≤ α * C * envelope x := by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hu.nonneg z))]
    unfold envelope
    nlinarith [mul_le_mul_of_nonneg_left (hb z).1 ha.le, mul_pos ha hc,
      mul_nonneg (mul_pos ha hc).le (norm_nonneg x)]
  calc
    _ ≤ A ^ α * (C * ((A + A ^ 2) * envelope x) + α * C * envelope x) := by
      exact mul_le_mul hr ((norm_sub_le _ _).trans (add_le_add
        (((fderiv ℝ u z).le_opNorm v).trans (mul_le_mul (hb z).2.1 hdir (norm_nonneg _) hc.le))
        hu')) (norm_nonneg _) (by positivity)
    _ = D * B * envelope x := by unfold D B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (by unfold envelope; positivity)

private lemma profile_flow (hu : Solution p u) (hp : 1 < p) (ha : 0 < α)
    (hα : α * (p - 1) = 2) {C : ℝ} (hc : 0 < C)
    (hb : ∀ z, u z ≤ C ∧ ‖fderiv ℝ u z‖ ≤ C ∧ ‖spatial (spatial u) z‖ ≤ C)
    (k : ℝ) : Flow (α / 2) p (profile α u k) := by
  refine ⟨by positivity, hp, ?_, ?_, profile_slice hu hc hb α k, profile_equation hu hα k,
    profile_control hu hp ha hc hb k, ?_⟩
  · unfold profile
    dsimp only
    apply ContDiff.mul
    · exact ((contDiff_snd.neg.div_const _).exp).rpow_const_of_ne fun _ => (Real.exp_pos _).ne'
    · apply hu.smooth.comp
      fun_prop
  · intro z
    exact mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) (hu.nonneg _)
  · have ht : Tendsto lengthAt atTop (𝓝 0) := by
      have ht' : Tendsto (fun s : ℝ => s / 2) atTop atTop :=
        tendsto_id.atTop_div_const (by norm_num)
      unfold lengthAt
      simpa only [Function.comp_def, neg_div] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp ht'
    have h := (ht.rpow_const (Or.inr ha.le)).mul (tendsto_const_nhds (x := C))
    rw [Real.zero_rpow ha.ne', zero_mul] at h
    filter_upwards [h.eventually_le_const zero_lt_one] with s hs
    intro x
    exact (mul_le_mul_of_nonneg_left (hb (pointAt k s x)).1
      (Real.rpow_nonneg (Real.exp_pos _).le α)).trans hs

/-! ## Energy and mass -/

private def moment (q : ℝ) (w : Z → ℝ) (s : ℝ) := ∫ x, value w s x ^ q ∂gaussian N
private def loss (w : Z → ℝ) (s : ℝ) := ∫ x, rate w s x ^ 2 ∂gaussian N
private def quadratic (b : ℝ) (w : Z → ℝ) (s : ℝ) := pairing b (value w s) (value w s)
private def energy (b p : ℝ) (w : Z → ℝ) (s : ℝ) :=
  quadratic b w s / 2 - moment (p + 1) w s / (p + 1)

private lemma Flow.time (h : Flow b p w) (s : ℝ) (x : X) :
    HasDerivAt (fun t => value w t x) (rate w s x) s := by
  have hd : Differentiable ℝ (fun t : ℝ => w (x, t)) :=
    (h.smooth.differentiable one_ne_zero).comp ((differentiable_const x).prodMk differentiable_id)
  exact (hd s).hasDerivAt

private lemma Flow.rate_cont (h : Flow b p w) : Continuous (fun z : Z => rate w z.2 z.1) := by
  simp_rw [time_line h.smooth]
  exact (h.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma Flow.power_int (h : Flow b p w) (s : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x => value w s x ^ q) (gaussian N) := by
  obtain ⟨C, _, hb⟩ := h.control s
  have hc := (h.slice s).smooth.continuous.rpow_const (fun _ => Or.inr hq)
  refine (integrable_const (C ^ q)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ value w s x from h.nn _) _)]
  exact Real.rpow_le_rpow (h.nn _) (hb s le_rfl x).1 hq

private lemma Flow.rate_int (h : Flow b p w) (s : ℝ) : Integrable (rate w s) (gaussian N) := by
  obtain ⟨C, hC, hb⟩ := h.control s
  exact int_bound (h.rate_cont.comp (continuous_id.prodMk (continuous_const (y := s))))
    hC.le (fun x => (hb s le_rfl x).2.2)

private lemma Flow.loss_int (h : Flow b p w) (s : ℝ) :
    Integrable (fun x => rate w s x ^ 2) (gaussian N) := by
  obtain ⟨C, hC, hb⟩ := h.control s
  have hc : Continuous (rate w s) := h.rate_cont.comp (continuous_id.prodMk continuous_const)
  refine (int_envelope.const_mul (C ^ 2)).mono' (hc.pow 2).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  rw [norm_pow, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb s le_rfl x).2.2 _

private lemma Flow.loss_cont (h : Flow b p w) : Continuous (loss w) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  obtain ⟨C, _, hb⟩ := h.control (s - 1)
  have hx (t : ℝ) : Continuous (rate w t) :=
    h.rate_cont.comp (continuous_id.prodMk continuous_const)
  refine continuousAt_of_dominated (F := fun t x => rate w t x ^ 2)
    (Eventually.of_forall fun t => ((hx t).pow 2).aestronglyMeasurable) ?_
    (int_envelope.const_mul (C ^ 2)) ?_
  · filter_upwards [le_mem_nhds (sub_lt_self s zero_lt_one)] with t ht
    refine Eventually.of_forall fun x => ?_
    rw [norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb t ht x).2.2 _
  · exact Eventually.of_forall fun x => ((h.rate_cont.comp
      ((continuous_const (y := x)).prodMk continuous_id)).pow 2).continuousAt

private lemma Flow.moment_cont (h : Flow b p w) {q : ℝ} (hq : 0 ≤ q) :
    Continuous (moment q w) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  obtain ⟨C, _, hb⟩ := h.control (s - 1)
  refine continuousAt_of_dominated (F := fun t x => value w t x ^ q)
    (Eventually.of_forall fun t => (h.power_int t hq).aestronglyMeasurable) ?_
    (integrable_const (C ^ q)) ?_
  · filter_upwards [le_mem_nhds (sub_lt_self s zero_lt_one)] with t ht
    refine Eventually.of_forall fun x => ?_
    have hn : 0 ≤ value w t x := h.nn _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn _)]
    exact Real.rpow_le_rpow hn (hb t ht x).1 hq
  · exact Eventually.of_forall fun x => (h.time s x).continuousAt.rpow_const (Or.inr hq)

private lemma Flow.moment_deriv (h : Flow b p w) (s : ℝ) {q : ℝ} (hq : 1 ≤ q) :
    HasDerivAt (moment q w) (q * ∫ x, value w s x ^ (q - 1) * rate w s x ∂gaussian N) s := by
  obtain ⟨C, hC, hb⟩ := h.control (s - 1)
  have hq0 := zero_le_one.trans hq
  have hq1 := sub_nonneg.mpr hq
  let D := q * C ^ (q - 1) * C
  have hd : 0 ≤ D := by unfold D; positivity
  have hi : Integrable (fun x : X => D * envelope x) (gaussian N) := by
    apply int_bound (C := D) (by unfold envelope; fun_prop) hd
    exact fun x => le_of_eq (Real.norm_of_nonneg (by unfold envelope; positivity))
  let V := fun t x => q * (value w t x ^ (q - 1) * rate w t x)
  have hc : Continuous (rate w s) := h.rate_cont.comp (continuous_id.prodMk continuous_const)
  have hm : Continuous (V s) := continuous_const.mul
    (((h.slice s).smooth.continuous.rpow_const (fun _ => Or.inr hq1)).mul hc)
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => value w t x ^ q) (F' := V) (s := Ici (s - 1))
    (Ici_mem_nhds (by linarith : s - 1 < s))
    (Eventually.of_forall fun t => (h.power_int t hq0).aestronglyMeasurable)
    (h.power_int s hq0) hm.aestronglyMeasurable ?_ hi ?_).2
  · apply Eventually.of_forall
    intro x t ht
    have hn : 0 ≤ value w t x := h.nn _
    unfold V D
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hq0,
      Real.norm_of_nonneg (Real.rpow_nonneg hn _), mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (Real.rpow_le_rpow hn (hb t ht x).1 hq1) (hb t ht x).2.2 (norm_nonneg _)
      (by positivity)) hq0
  · apply Eventually.of_forall
    intro x t _
    unfold V
    convert (h.time t x).rpow_const (Or.inr hq) using 1
    ring

private lemma Flow.residual_int (h : Flow b p w) (s : ℝ) :
    Integrable (residual p w s) (gaussian N) := by
  exact (h.power_int s (zero_le_one.trans h.hp.le)).sub (h.rate_int s)

private lemma Flow.pair (h : Flow b p w) (s t : ℝ) :
    (∫ x, value w s x * residual p w t x ∂gaussian N) = pairing b (value w s) (value w t) := by
  simp_rw [h.equation t]
  exact pairing_eq b (h.slice s) (h.slice t)

private lemma Flow.quadratic_slope (h : Flow b p w) (s t : ℝ) :
    slope (quadratic b w) s t = ∫ x, slope (fun r => value w r x) s t *
      (residual p w t x + residual p w s x) ∂gaussian N := by
  have symm : pairing b (value w t) (value w s) = pairing b (value w s) (value w t) := by
    unfold pairing
    congr 2
    · apply integral_congr_ae
      exact Eventually.of_forall fun _ => mul_comm _ _
    · funext i
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => mul_comm _ _
  have hi (a d) := (h.slice a).weighted (h.residual_int d)
  have eq (x) : slope (fun r => value w r x) s t * (residual p w t x + residual p w s x) =
      ((value w t x * residual p w t x + value w t x * residual p w s x) -
        (value w s x * residual p w t x + value w s x * residual p w s x)) / (t - s) := by
    rw [slope_def_field]
    ring
  have hi' (r) : Integrable (fun x => value w r x * residual p w t x +
      value w r x * residual p w s x) (gaussian N) := (hi r t).add (hi r s)
  simp_rw [eq]
  rw [integral_div, integral_sub (hi' t) (hi' s),
    integral_add (hi t t) (hi t s), integral_add (hi s t) (hi s s),
    h.pair, h.pair, h.pair, h.pair, symm, slope_def_field]
  unfold quadratic
  ring

private lemma Flow.quadratic_deriv (h : Flow b p w) (s : ℝ) :
    HasDerivAt (quadratic b w)
      (2 * ∫ x, rate w s x * residual p w s x ∂gaussian N) s := by
  obtain ⟨C, hC, hb⟩ := h.control (s - 1)
  have hs : s - 1 ≤ s := by linarith
  have hp := zero_lt_one.trans h.hp
  have hres (t : ℝ) : Continuous (residual p w t) := by
    have hrt : Continuous (rate w t) := h.rate_cont.comp (continuous_id.prodMk continuous_const)
    exact ((h.slice t).smooth.continuous.rpow_const (fun _ => Or.inr hp.le)).sub hrt
  have hbound (t) (ht : s - 1 ≤ t) (x) : ‖residual p w t x‖ ≤ 2 * C * envelope x := by
    have hn : 0 ≤ value w t x := h.nn _
    apply (norm_sub_le _ _).trans
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn p)]
    have h1 : C ≤ C * envelope x := le_mul_of_one_le_right hC.le
      (le_add_of_nonneg_right (norm_nonneg _))
    linarith [(hb t ht x).2.1, (hb t ht x).2.2]
  let F := fun t x => slope (fun r => value w r x) s t *
    (residual p w t x + residual p w s x)
  have hi : Integrable (fun x : X => 4 * C ^ 2 * envelope x ^ 2) (gaussian N) :=
    int_envelope.const_mul _
  rw [hasDerivAt_iff_tendsto_slope, ← integral_const_mul]
  rw [show slope (quadratic b w) s = fun t => ∫ x, F t x ∂gaussian N from
    funext fun t => h.quadratic_slope s t]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hi
  · apply Eventually.of_forall
    intro x
    have ht : Tendsto (residual p w · x) (𝓝[≠] s) (𝓝 (residual p w s x)) := by
      have hc : Continuous (fun t => rate w t x) :=
        h.rate_cont.comp ((continuous_const (y := x)).prodMk continuous_id)
      exact ((h.time s x).continuousAt.rpow_const (Or.inr hp.le) |>.sub
        hc.continuousAt).continuousWithinAt.tendsto
    have he := (h.time s x).tendsto_slope.mul (ht.add (tendsto_const_nhds
      (x := residual p w s x)))
    rw [show rate w s x * (residual p w s x + residual p w s x) =
      2 * (rate w s x * residual p w s x) by ring] at he
    exact he
  · apply Eventually.of_forall
    intro t
    have hc : Continuous (F t) := by
      unfold F
      simp_rw [slope_def_field]
      exact (((h.slice t).smooth.continuous.sub (h.slice s).smooth.continuous).div_const _).mul
        ((hres t).add (hres s))
    exact hc.aestronglyMeasurable
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (sub_lt_self s zero_lt_one)),
      self_mem_nhdsWithin] with t ht ht'
    apply Eventually.of_forall
    intro x
    have hsl : ‖slope (fun r => value w r x) s t‖ ≤ C * envelope x := by
      rw [slope_def_field, norm_div]
      apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (show t ≠ s from ht')))).mpr
      exact (convex_Ici (s - 1)).norm_image_sub_le_of_norm_deriv_le
        (fun y _ => (h.time y x).differentiableAt) (fun y hy => (hb y hy x).2.2) hs ht
    unfold F
    rw [norm_mul]
    apply (mul_le_mul hsl ((norm_add_le _ _).trans (add_le_add (hbound t ht x)
      (hbound s hs x))) (norm_nonneg _) (by unfold envelope; positivity)).trans
    exact le_of_eq (by ring)

private lemma Flow.energy_deriv (h : Flow b p w) (s : ℝ) :
    HasDerivAt (energy b p w) (-loss w s) s := by
  have hp := h.hp
  have hn : 0 < p + 1 := by linarith
  have hr := h.rate_int s
  obtain ⟨C, _, hb⟩ := h.control s
  have hmix : Integrable (fun x => value w s x ^ p * rate w s x) (gaussian N) := by
    apply hr.bdd_mul (h.power_int s (by linarith : 0 ≤ p)).aestronglyMeasurable (c := C)
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ value w s x from h.nn _) _)]
    exact (hb s le_rfl x).2.1
  have eq (x : X) : rate w s x * residual p w s x =
      value w s x ^ p * rate w s x - rate w s x ^ 2 := by unfold residual; ring
  have hQ := h.quadratic_deriv s
  simp_rw [eq, integral_sub hmix (h.loss_int s)] at hQ
  have hJ := h.moment_deriv s (by linarith : 1 ≤ p + 1)
  rw [add_sub_cancel_right] at hJ
  convert (hQ.div_const 2).sub (hJ.div_const (p + 1)) using 1
  · rfl
  unfold loss
  field_simp
  ring

private lemma Flow.square_deriv (h : Flow b p w) (s : ℝ) :
    HasDerivAt (moment 2 w) (2 * (moment (p + 1) w s - quadratic b w s)) s := by
  have hp := zero_lt_one.trans h.hp
  have eq (x : X) : value w s x * residual p w s x =
      value w s x ^ (p + 1) - value w s x * rate w s x := by
    have hn : 0 ≤ value w s x := h.nn _
    rw [residual, mul_sub, Real.rpow_add_of_nonneg hn hp.le zero_le_one, Real.rpow_one,
      mul_comm (value w s x ^ p)]
  have hs := h.moment_deriv s (by norm_num : (1 : ℝ) ≤ 2)
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hs
  simp only [Real.rpow_one] at hs
  unfold quadratic
  rw [← h.pair]
  simp_rw [eq]
  rw [integral_sub (h.power_int s (by positivity : 0 ≤ p + 1))
    ((h.slice s).weighted (h.rate_int s))]
  unfold moment at *
  rw [sub_sub_cancel]
  exact hs

private lemma Flow.mass_deriv (h : Flow b p w) (s : ℝ) :
    HasDerivAt (moment 1 w) (moment p w s - b * moment 1 w s) s := by
  have hs := h.moment_deriv s (le_refl (1 : ℝ))
  simp only [sub_self, Real.rpow_zero, one_mul] at hs
  have hzero : fderiv ℝ (fun _ : X => (1 : ℝ)) = fun _ => 0 :=
    funext fun y => (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) y).fderiv
  have hc : Slice (fun _ : X => 1) := by
    refine ⟨contDiff_const, 1, zero_lt_one, fun x => ?_⟩
    rw [hzero, (hasFDerivAt_const (𝕜 := ℝ) (0 : X →L[ℝ] ℝ) x).fderiv]
    refine ⟨by simp, by simp, ?_⟩
    exact le_trans (norm_zero (E := X →L[ℝ] X →L[ℝ] ℝ)).le zero_le_one
  have H := pairing_eq b hc (h.slice s)
  simp only [← h.equation, one_mul, pairing, slopeAt, hzero, zero_apply, zero_mul,
    integral_zero, Finset.sum_const_zero, add_zero] at H
  unfold residual at H
  rw [integral_sub (h.power_int s (zero_le_one.trans h.hp.le)) (h.rate_int s)] at H
  convert hs using 1
  simp only [moment, Real.rpow_one]
  linarith

private lemma Flow.energy_floor (h : Flow b p w) (s : ℝ) : -1 ≤ energy b p w s := by
  have hanti : Antitone (energy b p w) := by
    apply antitone_of_deriv_nonpos (fun t => (h.energy_deriv t).differentiableAt)
    intro t
    rw [(h.energy_deriv t).deriv]
    exact neg_nonpos.mpr (integral_nonneg fun x => sq_nonneg _)
  obtain ⟨t, ht, hts⟩ := (h.small.and (eventually_ge_atTop s)).exists
  apply le_trans _ (hanti hts)
  have hn : 0 ≤ quadratic b w t := by
    unfold quadratic pairing
    exact add_nonneg (mul_nonneg h.hb.le (integral_nonneg fun _ => mul_self_nonneg _))
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => mul_self_nonneg _)
  have hp := h.hp
  have hq : 0 ≤ p + 1 := by linarith
  have hJ : moment (p + 1) w t ≤ 1 := by
    apply le_trans (integral_mono (h.power_int t hq) (integrable_const (1 : ℝ)) ?_)
    · simp
    intro x
    exact Real.rpow_le_one (h.nn _) (ht x) hq
  have hh : moment (p + 1) w t / (p + 1) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  unfold energy
  linarith

private lemma Flow.loss_identity (h : Flow b p w) (a d : ℝ) :
    (∫ t in a..d, loss w t) = energy b p w a - energy b p w d := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun t => -loss w t) (fun t _ => h.energy_deriv t)
    (h.loss_cont.neg.intervalIntegrable a d)
  rw [intervalIntegral.integral_neg] at he
  linarith

private lemma Flow.energy_upper (h : Flow b p w) (a : ℝ) :
    energy b p w a ≤ 1 + ∫ t in a - 2..a, moment (p + 1) w t := by
  have hp := h.hp
  let J := moment (p + 1) w
  let B := moment 2 w
  let Q := quadratic b w
  have cJ : Continuous J := h.moment_cont (by linarith)
  have cB : Continuous B := h.moment_cont (by norm_num)
  have cQ : Continuous Q := continuous_iff_continuousAt.mpr fun s =>
    (h.quadratic_deriv s).continuousAt
  have hJ (t) : 0 ≤ J t := integral_nonneg fun x => Real.rpow_nonneg (h.nn _) _
  have hB (t) : B t ≤ 1 + J t := by
    have h₁ := h.power_int t (by norm_num : (0 : ℝ) ≤ 2)
    have h₂ := h.power_int t (by linarith : 0 ≤ p + 1)
    have hle : ∀ x, value w t x ^ (2 : ℝ) ≤ 1 + value w t x ^ (p + 1) := by
      intro x
      have hn : 0 ≤ value w t x := h.nn _
      rcases le_total (value w t x) 1 with h' | h'
      · exact (Real.rpow_le_one hn h' (by norm_num : (0 : ℝ) ≤ 2)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg hn _))
      · exact (Real.rpow_le_rpow_of_exponent_le h' (by linarith : (2 : ℝ) ≤ p + 1)).trans
          (le_add_of_nonneg_left zero_le_one)
    have hsum : Integrable (fun x => 1 + value w t x ^ (p + 1)) (gaussian N) :=
      (integrable_const (1 : ℝ)).add h₂
    have hi := integral_mono h₁ hsum hle
    rw [integral_add (integrable_const _) h₂] at hi
    simpa [B, J, moment] using hi
  obtain ⟨s, hs, hm⟩ := (isCompact_Icc (a := a - 2) (b := a - 1)).exists_isMinOn
    ⟨a - 2, left_mem_Icc.mpr (by linarith)⟩ cB.continuousOn
  have has : s ≤ a := by linarith [hs.2]
  have hsa : 1 ≤ a - s := by linarith [hs.2]
  let I := ∫ t in a - 2..a, J t
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith) (fun t _ => hJ t)
  have subJ {c d : ℝ} (hc : a - 2 ≤ c) (hcd : c ≤ d) (hd : d ≤ a) :
      (∫ t in c..d, J t) ≤ I := intervalIntegral.integral_mono_interval hc hcd hd
        (Eventually.of_forall hJ) (cJ.intervalIntegrable _ _)
  have hsB : B s ≤ 1 + I := by
    have hle := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => B s)
      (g := fun t => 1 + J t)
      (by linarith : a - 2 ≤ a - 1) (continuous_const.intervalIntegrable _ _)
      ((continuous_const.add cJ).intervalIntegrable _ _)
      (fun t ht => (show B s ≤ B t from hm ht).trans (hB t))
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (cJ.intervalIntegrable _ _), intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul, show a - 1 - (a - 2) = 1 by ring, one_mul, one_mul] at hle
    exact hle.trans (add_le_add le_rfl (subJ le_rfl (by linarith) (by linarith)))
  have hq : (∫ t in s..a, Q t) ≤ I + B s / 2 := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := fun t => 2 * (J t - Q t)) (fun t _ => h.square_deriv t)
      ((continuous_const.mul (cJ.sub cQ)).intervalIntegrable s a)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (cJ.intervalIntegrable s a) (cQ.intervalIntegrable s a)] at hi
    have hn : 0 ≤ B a := integral_nonneg fun _ => Real.rpow_nonneg (h.nn _) _
    change 2 * (_ - _) = B a - B s at hi
    linarith [subJ hs.1 has le_rfl]
  have hle : ∀ t ∈ Icc s a, 2 * energy b p w a ≤ Q t := by
    intro t ht
    have hanti : energy b p w a ≤ energy b p w t := sub_nonneg.mp (by
      rw [← h.loss_identity]
      exact intervalIntegral.integral_nonneg ht.2 (fun r _ => integral_nonneg fun _ => sq_nonneg _))
    have heq : energy b p w t = Q t / 2 - J t / (p + 1) := rfl
    linarith [div_nonneg (hJ t) (by linarith : 0 ≤ p + 1)]
  have hq' := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => 2 * energy b p w a)
    has (continuous_const.intervalIntegrable _ _) (cQ.intervalIntegrable _ _) hle
  rw [intervalIntegral.integral_const, smul_eq_mul] at hq'
  change energy b p w a ≤ 1 + I
  rcases le_or_gt (energy b p w a) 0 with hneg | hpos
  · linarith
  nlinarith [mul_le_mul_of_nonneg_right hsa hpos.le]

private lemma Flow.loss_window (h : Flow b p w) (a d : ℝ) :
    (∫ t in a..d, loss w t) ≤ 2 + ∫ t in a - 2..a, moment (p + 1) w t := by
  rw [h.loss_identity a d]
  linarith [h.energy_upper a, h.energy_floor d]

private lemma mass_constant (hb : 0 < b) (hp : 1 < p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x : ℝ, 0 ≤ x → (b + 1) * x ≤ x ^ p + A := by
  obtain ⟨R, hR, hr⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually (eventually_ge_atTop (b + 1)))).exists
  refine ⟨(b + 1) * R, one_le_mul_of_one_le_of_one_le (by linarith) hR.le, ?_⟩
  intro x hx
  rcases le_total x R with h | h
  · exact (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ b + 1)).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hx p))
  · have hx0 : 0 < x := by linarith
    have hle := hr.trans (Real.rpow_le_rpow (by linarith) h (sub_nonneg.mpr hp.le))
    rw [Real.rpow_sub_one hx0.ne'] at hle
    exact ((le_div_iff₀ hx0).mp hle).trans (le_add_of_nonneg_right (by
      exact mul_nonneg (by linarith) (by linarith)))

private lemma Flow.mass_bound (h : Flow b p w) {A : ℝ} (hA : 1 ≤ A)
    (hg : ∀ x : ℝ, 0 ≤ x → (b + 1) * x ≤ x ^ p + A) (s : ℝ) : moment 1 w s ≤ A := by
  let T := fun t => Real.exp (-t) * (moment 1 w t - A)
  have hd (t : ℝ) : HasDerivAt T (Real.exp (-t) *
      (moment p w t + A - (b + 1) * moment 1 w t)) t := by
    convert ((hasDerivAt_id' t).neg.exp.mul ((h.mass_deriv t).sub_const A)) using 1
    simp only [Pi.neg_apply]
    ring
  have hm : Monotone T := by
    apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    apply mul_nonneg (Real.exp_pos _).le
    apply sub_nonneg.mpr
    have hi : Integrable (value w t) (gaussian N) := by
      simpa using h.power_int t (zero_le_one : (0 : ℝ) ≤ 1)
    have hp := h.power_int t (zero_le_one.trans h.hp.le)
    have hh : Integrable (fun x => value w t x ^ p + A) (gaussian N) := hp.add (integrable_const A)
    have hle := integral_mono (hi.const_mul (b + 1)) hh (fun x => hg _ (h.nn _))
    rw [integral_const_mul, integral_add hp (integrable_const A)] at hle
    simpa [moment] using hle
  obtain ⟨t, ht, hst⟩ := (h.small.and (eventually_ge_atTop s)).exists
  have hsmall : moment 1 w t ≤ 1 := by
    have hi : Integrable (value w t) (gaussian N) := by
      simpa using h.power_int t (zero_le_one : (0 : ℝ) ≤ 1)
    simpa [moment] using integral_mono hi (integrable_const (1 : ℝ)) ht
  have hT : T t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (sub_nonpos.mpr (hsmall.trans hA))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right ((hm hst).trans hT) (Real.exp_pos _))

private lemma Flow.mass_window (h : Flow b p w) {A : ℝ} (hA : 1 ≤ A)
    (hg : ∀ x : ℝ, 0 ≤ x → (b + 1) * x ≤ x ^ p + A) (a : ℝ) :
    (∫ t in a - 2..a, moment p w t) ≤ (2 * b + 1) * A := by
  have ci := (h.moment_cont (zero_le_one.trans h.hp.le)).intervalIntegrable
    (μ := volume) (a - 2) a
  have cb : Continuous (fun t => b * moment 1 w t) :=
    continuous_const.mul (h.moment_cont zero_le_one)
  have cm := cb.intervalIntegrable (μ := volume) (a - 2) a
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun t => moment p w t - b * moment 1 w t) (fun t _ => h.mass_deriv t) (ci.sub cm)
  rw [intervalIntegral.integral_sub ci cm] at hint
  have hle := intervalIntegral.integral_mono_on (by linarith : a - 2 ≤ a) cm
    (continuous_const.intervalIntegrable _ _)
    (fun t _ => mul_le_mul_of_nonneg_left (h.mass_bound hA hg t) h.hb.le)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hnn : 0 ≤ moment 1 w (a - 2) := integral_nonneg fun x => Real.rpow_nonneg (h.nn _) _
  linarith [h.mass_bound hA hg a]

/-! ## Window bounds in space-time -/

/-- The closed time strip from `a` to `d` with unrestricted spatial coordinates. -/
@[expose] public def strip (N : ℕ) (a d : ℝ) : Set (EuclideanSpace ℝ (Fin N) × ℝ) :=
  univ ×ˢ Icc a d

/-- Multiply a space-time density by the spatial heat kernel at time one. -/
@[expose] public def weighted (F : Z → ℝ) (z : Z) : ℝ := heatKernel X 1 z.1 * F z

/-- Squared time derivative of a field, without a spatial weight. -/
@[expose] public def speedSq (w : Z → ℝ) (z : Z) : ℝ := deriv (fun t => w (z.1, t)) z.2 ^ 2

private lemma strip_formula {F : Z → ℝ} (hc : Continuous F) (hn : ∀ z, 0 ≤ F z)
    (hi : ∀ s, Integrable (fun x => F (x, s)) (gaussian N))
    (ht : Continuous (fun t => ∫ x, F (x, t) ∂gaussian N)) {a d : ℝ} (had : a ≤ d) :
    IntegrableOn (weighted F) (strip N a d) ∧
    (∫ z in strip N a d, weighted F z) = ∫ t in a..d, ∫ x, F (x, t) ∂gaussian N := by
  let μ : Measure Z := volume.prod (volume.restrict (Icc a d))
  have heq : (volume : Measure Z).restrict (strip N a d) = μ := by
    unfold strip μ
    rw [← Measure.restrict_univ (μ := (volume : Measure X)), Measure.prod_restrict]
    rfl
  have hg : Continuous (weighted F) := (kernel_cont.comp continuous_fst).mul hc
  have hint : Integrable (weighted F) μ := by
    refine (integrable_prod_iff' hg.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun t => (gauss_integrable _).mp (hi t)
    have hnorm (t : ℝ) (x : X) : ‖weighted F (x, t)‖ = heatKernel X 1 x * F (x, t) :=
      Real.norm_of_nonneg (mul_nonneg (heatKernel_pos zero_lt_one _).le (hn _))
    simp_rw [hnorm, ← gauss_int]
    exact ht.integrableOn_Icc
  constructor
  · unfold IntegrableOn
    rwa [heq]
  · rw [heq, integral_prod_symm _ hint, intervalIntegral.integral_of_le had,
      ← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae (Eventually.of_forall fun _ => (gauss_int _).symm)

/-- Let `u` be an entire nonnegative solution with `p > 1` and let `α > 0` satisfy
`α(p-1) = 2`. Suppose `u`, its joint first derivative and its spatial Hessian are bounded
by the same positive constant. Every backward profile is nonnegative and `C¹`. The Gaussian
integrals of its squared time derivative and its powers `p` and `p+1` are finite on every
finite time strip. A single positive constant bounds the `p`-moment on every two-unit window
for all profiles. The dissipation on any strip is at most two plus the `p+1`-moment on the
two units preceding it. -/
public theorem profile_windows (hu : Solution p u) (hp : 1 < p) (ha : 0 < α)
    (hα : α * (p - 1) = 2) {C : ℝ} (hc : 0 < C)
    (hb : ∀ z, u z ≤ C ∧ ‖fderiv ℝ u z‖ ≤ C ∧ ‖spatial (spatial u) z‖ ≤ C) :
    ∃ B > (0 : ℝ), ∀ k : ℝ, let w := profile α u k;
      ContDiff ℝ 1 w ∧ (∀ z, 0 ≤ w z) ∧ ∀ a d : ℝ, a ≤ d →
        IntegrableOn (weighted (speedSq w)) (strip N a d) ∧
        IntegrableOn (weighted (fun z => w z ^ p)) (strip N a d) ∧
        IntegrableOn (weighted (fun z => w z ^ (p + 1))) (strip N a d) ∧
        (∫ z in strip N (a - 2) a, weighted (fun z => w z ^ p) z) ≤ B ∧
        (∫ z in strip N a d, weighted (speedSq w) z) ≤
          2 + ∫ z in strip N (a - 2) a, weighted (fun z => w z ^ (p + 1)) z := by
  obtain ⟨A, hA, hg⟩ := mass_constant (by positivity : 0 < α / 2) hp
  have hA' := zero_lt_one.trans_le hA
  refine ⟨(2 * (α / 2) + 1) * A, by positivity, ?_⟩
  intro k w
  have h : Flow (α / 2) p w := profile_flow hu hp ha hα hc hb k
  refine ⟨h.smooth, h.nn, ?_⟩
  intro a d had
  have hm (q : ℝ) (hq : 0 ≤ q) (l r : ℝ) (hl : l ≤ r) :=
    strip_formula (F := fun z => w z ^ q) (h.smooth.continuous.rpow_const (fun _ => Or.inr hq))
      (fun z => Real.rpow_nonneg (h.nn z) _) (fun s => h.power_int s hq) (h.moment_cont hq) hl
  have hD := strip_formula (F := speedSq w) (h.rate_cont.pow 2) (fun z => sq_nonneg _)
    h.loss_int h.loss_cont had
  have hp0 := zero_le_one.trans hp.le
  have hp1 : 0 ≤ p + 1 := by linarith
  have hl : a - 2 ≤ a := by linarith
  refine ⟨hD.1, (hm p hp0 a d had).1, (hm _ hp1 a d had).1, ?_, ?_⟩
  · rw [(hm _ hp0 _ _ hl).2]
    exact h.mass_window hA hg a
  · rw [hD.2, (hm _ hp1 _ _ hl).2]
    exact h.loss_window a d

end MathlibExt.Analysis.PDE.EntireHeatThreshold

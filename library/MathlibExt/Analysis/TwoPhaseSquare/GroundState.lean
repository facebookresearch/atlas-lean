/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.Sine
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The ground-state identity

Write a smooth test `v` as the sine product times `w`. Testing the eigenfunction identity
against `v w` leaves the integral of the squared gradient of `w` with the squared sine weight.
-/

open MeasureTheory Set Filter Topology Function Real InnerProductSpace
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => Lp ℝ 2 (volume : Measure E)
local notation "V" => Lp E 2 (volume : Measure E)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

variable {v : E → ℝ} {u f : H} {g G : V}

private lemma second (x : E) :
    fderiv ℝ (fun y => fderiv ℝ sine y e₀) x e₀ = -sine x ∧
    fderiv ℝ (fun y => fderiv ℝ sine y e₁) x e₁ = -sine x := by
  have h₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have h₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have ex : (fun y => fderiv ℝ sine y e₀) =
      (fun y : E => cos (y 0)) * (fun y : E => sin (y 1)) := funext fun y => (sine_partials y).1
  have ey : (fun y => fderiv ℝ sine y e₁) =
      (fun y : E => sin (y 0)) * (fun y : E => cos (y 1)) := funext fun y => (sine_partials y).2
  rw [ex, ey]
  have h₀' : HasFDerivAt (fun y : E => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := h₀
  have h₁' : HasFDerivAt (fun y : E => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := h₁
  rw [(h₀'.cos.mul h₁'.sin).fderiv, (h₀'.sin.mul h₁'.cos).fderiv]
  simp [sine, mul_comm]

private lemma weak_sine (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    (∫ x, ⟪gradient sine x, gradient v x⟫) = 2 * ∫ x, sine x * v x := by
  let D (i : E) (f : E → ℝ) (x : E) := fderiv ℝ f x i
  have d (i : E) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D i f) :=
    (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const
  have c (i : E) : HasCompactSupport (D i v) :=
    (hc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L i) (by simp)
  have hi (i : E) : Integrable (fun x => D i sine x * D i v x) :=
    ((d i sine_smooth).continuous.mul (d i hv).continuous).integrable_of_hasCompactSupport
      (c i).mul_left
  have ibp (i : E) (h : ∀ x, D i (D i sine) x = -sine x) :
      (∫ x, D i sine x * D i v x) = ∫ x, sine x * v x := by
    have h' : (∫ x, D i sine x * D i v x) = -∫ x, D i (D i sine) x * v x :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (((d i (d i sine_smooth)).continuous.mul hv.continuous).integrable_of_hasCompactSupport
          hc.mul_left) (hi i)
        (((d i sine_smooth).continuous.mul hv.continuous).integrable_of_hasCompactSupport
          hc.mul_left)
        (fun x _ => (d i sine_smooth).differentiable (by simp) x) (fun x _ => hv.differentiable
          (by simp) x)
    simpa only [h, neg_mul, integral_neg, neg_neg] using h'
  have hcoord (i : Fin 2) (x) (f : E → ℝ) : gradient f x i = D (EuclideanSpace.single i 1) f x := by
    unfold D
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  simp_rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, hcoord]
  rw [integral_add (hi _) (hi _), ibp e₀ (fun x => (second x).1),
    ibp e₁ (fun x => (second x).2), two_mul]

/-- The zero-extended sine and its zero-extended gradient satisfy the weak eigenfunction
identity with eigenvalue two against each Dirichlet pair on the square. -/
public lemma sine_weak (hf : f =ᵐ[volume] square.indicator sine)
    (hG : G =ᵐ[volume] square.indicator (gradient sine)) (h : (u, g) ∈ dirichlet square) :
    ⟪G, g⟫ = 2 * ⟪f, u⟫ := by
  obtain ⟨v, k, hw, hu, hg⟩ := test_approx h
  refine tendsto_nhds_unique (tendsto_const_nhds.inner hg)
    (((tendsto_const_nhds.inner hu).const_mul (2 : ℝ)).congr' (Eventually.of_forall fun n => ?_))
  obtain ⟨w, hw, ev, ek⟩ := hw n
  have he : ⟪f, v n⟫ = ∫ x, sine x * w x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf, show v n =ᵐ[volume] w from ev] with x hx hx'
    rw [Real.inner_apply, hx, hx']
    by_cases h : x ∈ square
    · rw [indicator_of_mem h]
    · rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport w from
        fun e => h (hw.2.2 e)), mul_zero, mul_zero]
  change 2 * ⟪f, v n⟫ = ⟪G, k n⟫
  rw [he, ← weak_sine hw.1 hw.2.1, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hG, show k n =ᵐ[volume] gradient w from ek] with x hx hx'
  rw [hx, hx']
  by_cases h : x ∈ square
  · rw [indicator_of_mem h]
  · have ez := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport w from
      fun e => h (hw.2.2 e))
    rw [ez.gradient_eq]
    simp [gradient]

private lemma gradient_mul {w : E → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : E) :
    gradient (v * w) x = v x • gradient w x + w x • gradient v x := by
  apply (toDual ℝ E).injective
  rw [map_add, map_smul, map_smul, toDual_gradient, toDual_gradient, toDual_gradient,
    (((hv.differentiable (by simp)) x).hasFDerivAt.mul
      ((hw.differentiable (by simp)) x).hasFDerivAt).fderiv]

private lemma remainder {w : E → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    (∫ x, ‖fderiv ℝ (sine * w) x‖ ^ 2) - 2 * (∫ x, (sine * w) x ^ 2) =
      ∫ x, sine x ^ 2 * ‖fderiv ℝ w x‖ ^ 2 := by
  let v := sine * w
  have hv : ContDiff ℝ ∞ v := sine_smooth.mul hw
  have hvc : HasCompactSupport v := hc.mul_left
  have he := weak_sine (v := v * w) (hv.mul hw) hvc.mul_right
  have hmul : (∫ x, sine x * (v * w) x) = ∫ x, v x ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [v, Pi.mul_apply]; ring
  rw [hmul] at he
  have h₁ : Integrable (fun x => ‖fderiv ℝ v x‖ ^ 2) :=
    ((hv.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (p := 2)
      (hvc.fderiv ℝ)).norm.integrable_sq
  have h₂ : Integrable (fun x => ⟪gradient sine x, gradient (v * w) x⟫) := by
    have hgs : Continuous (gradient sine) :=
      (toDual ℝ E).symm.continuous.comp (sine_smooth.continuous_fderiv (by simp))
    have hgw : Continuous (gradient (v * w)) :=
      (toDual ℝ E).symm.continuous.comp ((hv.mul hw).continuous_fderiv (by simp))
    have hwc : HasCompactSupport (v * w) := hvc.mul_right
    have hgc : HasCompactSupport (gradient (v * w)) :=
      (hwc.fderiv ℝ).comp_left (g := (toDual ℝ E).symm) (map_zero _)
    apply (hgs.inner hgw).integrable_of_hasCompactSupport
    refine HasCompactSupport.intro hgc fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_right]
  change (∫ x, ‖fderiv ℝ v x‖ ^ 2) - 2 * (∫ x, v x ^ 2) = _
  rw [← he, ← integral_sub h₁ h₂]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← toDual_gradient (f := v), ← toDual_gradient (f := w),
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, gradient_mul hv hw]
  unfold v
  rw [gradient_mul sine_smooth hw, Pi.mul_apply, norm_add_sq_real]
  simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq, real_inner_comm (gradient sine x)
      (gradient w x)]
  ring

/-- Each smooth test supported compactly in the square factors through the sine product
with smooth compactly supported quotient. Its energy minus twice its mass is the integral
of the squared differential of the quotient times the squared sine product. -/
public lemma ground_identity (h : IsTestFunctionOn square v) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ v = sine * w ∧
      (∫ x, ‖fderiv ℝ v x‖ ^ 2) - 2 * (∫ x, v x ^ 2) =
        ∫ x, sine x ^ 2 * ‖fderiv ℝ w x‖ ^ 2 := by
  let w := v / sine
  have hw : ContDiff ℝ ∞ w := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ square
    · exact h.1.contDiffAt.div sine_smooth.contDiffAt (sine_pos hx).ne'
    · have he := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport v from
        fun hv => hx (h.2.2 hv))
      apply (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [he] with y hy
      simp [w, hy]
  have hc : HasCompactSupport w := by
    apply HasCompactSupport.of_support_subset_isCompact h.2.1
    rw [show w = v / sine from rfl, support_div']
    exact inter_subset_left.trans (subset_tsupport _)
  have he : v = sine * w := by
    ext x
    by_cases hx : x ∈ square
    · exact (mul_div_cancel₀ (v x) (sine_pos hx).ne').symm
    · have ez := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport v from
        fun hv => hx (h.2.2 hv))
      simp [w, ez]
  refine ⟨w, hw, hc, he, ?_⟩
  rw [he]
  exact remainder hw hc

/-- The squared gradient norm is at least twice the squared value norm on the closed
Dirichlet graph of the open square of side `π`. -/
public lemma ground_lower (h : (u, g) ∈ dirichlet square) : 2 * ‖u‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  obtain ⟨f, G, hw, hu, hg⟩ := test_approx h
  refine le_of_tendsto_of_tendsto' ((hu.norm.pow 2).const_mul _) (hg.norm.pow 2) ?_
  intro n
  obtain ⟨v, hv, eu, eg⟩ := hw n
  obtain ⟨w, -, -, -, e⟩ := ground_identity hv
  change 2 * ‖f n‖ ^ 2 ≤ ‖G n‖ ^ 2
  rw [gradient_energy (g := G n) (v := v) eg, mass_eq (u := f n) (v := v) eu, ← sub_nonneg, e]
  exact integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

end MathlibExt.Analysis.TwoPhaseSquare

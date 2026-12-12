/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Tests for the non-local Cahn–Hilliard tumour model with optimal therapy.

* The unit disc `{‖x‖² - 1 < 0}` of `ℝ²` is a bounded connected `C²` domain.
* The models on the disc with Gaussian kernel `J(z) = c e^{-‖z‖²}`, `c = 2e⁴/|Ω|`, double-well
  potential `F(s) = (s² - 1)²/4`, proliferation and therapy weights `P(s) = h(s) = 1/(1 + s²)`,
  `A = B = 1` and any chemotaxis coefficient `0 ≤ χ < 1` satisfy A1–A7, B1 (through
  `J ∈ W^{2,1}_loc`), B2, B3–B4, B7 and C4. Here `a(x) ≥ 2` on the disc, so
  `A F''(s) + B a(x) = 3s² - 1 + a(x) ≥ 1 > χ²` although `F''` is negative near `0`.
* Data hypotheses: constant initial data `φ₀ = 1/2`, `σ₀ = 1` are compatible in `H²`
  (condition (4.12)), in `M^{s,p}` (Definition 3.4) and in `M^{5/3,6}` with finite `W^{5/3,6}`
  norms; with bounded controls and a control problem with box bounds `0 ≤ u, v ≤ 1`, weights `1`
  and zero targets satisfying C1–C3, the data hypotheses of every wanted theorem hold together.
* Solution witnesses, with `χ = 0`, where `J ∗ c = c a` cancels the non-local terms on
  constants: the constant fields `φ ≡ 1/2`, `μ ≡ F'(1/2) = -3/8`, `σ ≡ 1` with controls
  `u ≡ 11/8`, `v ≡ 11/10`, so that `P(1/2)(σ - μ) = 11/10 = h(1/2) u`, are a strong, a weak and
  a maximal regular solution (`p = 5`, `ρ = 1`) with finite norms, and with `du = dv = 0` the
  zero fields solve the linearised system; a constant kernel is admissible (Definition 3.6) and
  `‖x‖²` is not.
* Control witnesses: for the control problem with control costs only (`α_u = β_v = 1`, the
  other weights `0`, box `0 ≤ u, v ≤ 1`), `p = r = 0` solve the adjoint system; the zero
  controls with the constant state `(1/2, -3/8, -3/8)` and initial data `(1/2, -3/8)` have
  cost `0`, so they are optimal and satisfy the variational inequality (5.34); `u ≡ 2` is not
  admissible.
* The pointwise projection `projectBox` clips to the box, and the structural theorems apply.
-/

open MeasureTheory Set Filter Function Metric
open scoped ENNReal RealInnerProductSpace ContDiff
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy
open Domains.Biology.CancerGenomics

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

local notation "E2" => EuclideanSpace ℝ (Fin 2)

local notation "disc" => ball (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The defining function `‖x‖² - 1` of the unit disc. -/
noncomputable def discρ (x : E2) : ℝ := ‖x‖ ^ 2 - 1

theorem hasFDerivAt_discρ (x : E2) : HasFDerivAt discρ (2 • innerSL ℝ x) x :=
  ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub_const 1

theorem disc_isC2Domain : IsC2Domain disc discρ := by
  refine ⟨(convex_ball (0 : E2) 1).isConnected (nonempty_ball.2 one_pos), isBounded_ball,
    (contDiff_norm_sq ℝ).sub contDiff_const, ?_, ?_⟩
  · ext x
    simp only [mem_ball, dist_zero_right, Set.mem_ofPred_eq, discρ]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  · intro x hx h
    rw [(hasFDerivAt_discρ x).fderiv] at h
    have h1 := congrArg (fun L : E2 →L[ℝ] ℝ => L x) h
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at h1
    simp only [discρ] at hx
    linarith

theorem volume_disc_pos : 0 < (volume disc).toReal :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

/-- The scale `c = 2e⁴/|Ω|` of the Gaussian kernel. -/
noncomputable def kscale : ℝ := 2 * Real.exp 4 / (volume disc).toReal

theorem kscale_pos : 0 < kscale := by unfold kscale; have := volume_disc_pos; positivity

/-- The Gaussian kernel `J(z) = c e^{-‖z‖²}`. -/
noncomputable def kernel (z : E2) : ℝ := kscale * Real.exp (-‖z‖ ^ 2)

/-- The gradient `∇J(z) = -2c e^{-‖z‖²} z`. -/
noncomputable def kernelGrad (z : E2) : E2 := (-2 * kscale * Real.exp (-‖z‖ ^ 2)) • z

/-- The Hessian field `v ↦ -2c e^{-‖z‖²} v + 4c e^{-‖z‖²} ⟪z, v⟫ z` of `J`. -/
noncomputable def kernelHess (z v : E2) : E2 :=
  (-2 * kscale * Real.exp (-‖z‖ ^ 2)) • v + (4 * kscale * Real.exp (-‖z‖ ^ 2) * ⟪z, v⟫) • z

theorem hasFDerivAt_negNormSq (z : E2) :
    HasFDerivAt (fun z : E2 => -‖z‖ ^ 2) (-(2 • innerSL ℝ z)) z :=
  (hasStrictFDerivAt_norm_sq z).hasFDerivAt.neg

theorem hasFDerivAt_kernel (z : E2) : HasFDerivAt kernel (innerSL ℝ (kernelGrad z)) z := by
  have h := ((hasFDerivAt_negNormSq z).exp).const_mul kscale
  have e : innerSL ℝ (kernelGrad z) =
      kscale • Real.exp (-‖z‖ ^ 2) • -(2 • innerSL ℝ z) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [kernelGrad]
    ring
  rw [e]
  exact h

theorem hasFDerivAt_kernelGrad_inner (v z : E2) :
    HasFDerivAt (fun x => ⟪kernelGrad x, v⟫) (innerSL ℝ (kernelHess z v)) z := by
  have hE := ((hasFDerivAt_negNormSq z).exp).const_mul (-2 * kscale)
  have hL : HasFDerivAt (fun x : E2 => ⟪x, v⟫) (innerSL ℝ v) z := by
    have := (innerSL ℝ v).hasFDerivAt (x := z)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [real_inner_comm]
  have h := hE.mul hL
  convert h using 1
  · funext x
    simp only [kernelGrad, inner_smul_left, RCLike.conj_to_real, Pi.mul_apply]
  · refine ContinuousLinearMap.ext fun w => ?_
    simp [kernelHess]
    ring

theorem continuous_kernelGrad : Continuous kernelGrad := by unfold kernelGrad; fun_prop

theorem continuous_kernelHess (v : E2) : Continuous fun z => kernelHess z v := by
  unfold kernelHess; fun_prop

theorem continuous_kernel : Continuous kernel := by unfold kernel; fun_prop

theorem mem_disc_norm_sub_lt {x y : E2} (hx : x ∈ disc) (hy : y ∈ disc) : ‖x - y‖ < 2 := by
  simp only [mem_ball, dist_zero_right] at hx hy
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ < 2 := by linarith

theorem integrableOn_disc {f : E2 → ℝ} (hf : Continuous f) : IntegrableOn f disc :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
    ball_subset_closedBall

theorem integrableOn_disc_vec {f : E2 → E2} (hf : Continuous f) : IntegrableOn f disc :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
    ball_subset_closedBall

theorem setIntegral_disc_const (c : ℝ) : ∫ _ in disc, c = (volume disc).toReal * c := by
  rw [setIntegral_const, smul_eq_mul, measureReal_def]

/-- The witness model on the unit disc, with chemotaxis coefficient `χ`. -/
noncomputable def model (χ : ℝ) : Model 2 where
  Ω := disc
  T := 1
  A := 1
  B := 1
  χ := χ
  J := kernel
  F := fun s => (s ^ 2 - 1) ^ 2 / 4
  P := fun s => 1 / (1 + s ^ 2)
  h := fun s => 1 / (1 + s ^ 2)

theorem kernelMass_ge (χ : ℝ) {x : E2} (hx : x ∈ disc) : 2 ≤ (model χ).kernelMass x := by
  have hint : IntegrableOn (fun y => kernel (x - y)) disc :=
    integrableOn_disc (continuous_kernel.comp (continuous_const.sub continuous_id))
  have hle : ∀ y ∈ disc, kscale * Real.exp (-4) ≤ kernel (x - y) := by
    intro y hy
    have h := mem_disc_norm_sub_lt hx hy
    unfold kernel
    have hk := kscale_pos.le
    gcongr
    nlinarith [norm_nonneg (x - y)]
  have h2 := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint
    measurableSet_ball hle
  rw [setIntegral_disc_const] at h2
  have e : (volume disc).toReal * (kscale * Real.exp (-4)) = 2 := by
    unfold kscale
    have := volume_disc_pos
    rw [Real.exp_neg]
    field_simp
  change 2 ≤ ∫ y in disc, kernel (x - y)
  linarith

theorem kernelMass_nonneg (χ : ℝ) (x : E2) : 0 ≤ (model χ).kernelMass x :=
  integral_nonneg fun y => by unfold model kernel; simp only; have := kscale_pos; positivity

theorem deriv_F : deriv (fun s : ℝ => (s ^ 2 - 1) ^ 2 / 4) = fun s => s ^ 3 - s := by
  funext s
  have h0 : HasDerivAt (fun s : ℝ => s ^ 2 - 1) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).sub_const 1
  have h1 := (h0.pow 2).div_const 4
  have h : HasDerivAt (fun s : ℝ => (s ^ 2 - 1) ^ 2 / 4) (s ^ 3 - s) s := by
    convert h1 using 1; push_cast; ring
  exact h.deriv

theorem iteratedDeriv_two_F (s : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => (s ^ 2 - 1) ^ 2 / 4) s = 3 * s ^ 2 - 1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_F]
  have h : HasDerivAt (fun s : ℝ => s ^ 3 - s) (3 * s ^ 2 - 1) s := by
    have h := (hasDerivAt_pow 3 s).sub (hasDerivAt_id' s)
    convert h using 1
  exact h.deriv

theorem A5_F (s : ℝ) : |deriv (fun s : ℝ => (s ^ 2 - 1) ^ 2 / 4) s| ^ (4 / 3 : ℝ) ≤
    32 * ((s ^ 2 - 1) ^ 2 / 4) + 12 := by
  rw [deriv_F]
  have hF : 0 ≤ (s ^ 2 - 1) ^ 2 / 4 := by positivity
  rcases le_total |s| 1 with hs | hs
  · have hb : |s ^ 3 - s| ≤ 2 := by
      have h1 : |s| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg s) hs
      calc |s ^ 3 - s| ≤ |s ^ 3| + |s| := abs_sub _ _
        _ = |s| ^ 3 + |s| := by rw [abs_pow]
        _ ≤ 2 := by linarith
    have h2 : |s ^ 3 - s| ^ (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hb (by norm_num)
    have h3 : (2 : ℝ) ^ (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    linarith
  · have hb : |s ^ 3 - s| ≤ |s| ^ 3 := by
      have e : s ^ 3 - s = s * (s ^ 2 - 1) := by ring
      have hs2 : 1 ≤ s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
      rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ s ^ 2 - 1)]
      have : |s| ^ 3 = |s| * s ^ 2 := by rw [← sq_abs s]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
    have h2 : |s ^ 3 - s| ^ (4 / 3 : ℝ) ≤ (|s| ^ 3) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hb (by norm_num)
    have h3 : (|s| ^ 3) ^ (4 / 3 : ℝ) = s ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg s)]
      norm_num
      rw [show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring, sq_abs]; ring
    nlinarith [sq_nonneg (s ^ 2 - 2)]

theorem contDiff_P : ContDiff ℝ ⊤ (fun s : ℝ => 1 / (1 + s ^ 2)) :=
  contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) fun s => by positivity

theorem P_le_one (s : ℝ) : |1 / (1 + s ^ 2)| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by nlinarith [sq_nonneg s]) (by positivity)

theorem standingHypotheses {χ : ℝ} (hχ₀ : 0 ≤ χ) (hχ₁ : χ < 1) :
    (model χ).StandingHypotheses := by
  refine ⟨⟨one_pos, one_pos, hχ₀⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- A2
    refine ⟨⟨kernelGrad, isWeakGradientOn_of_hasFDerivAt hasFDerivAt_kernel continuous_kernelGrad
      univ, 4 * kscale * (volume disc).toReal, fun x hx => ⟨integrableOn_disc_vec
        (continuous_kernelGrad.comp (continuous_const.sub continuous_id)), ?_⟩⟩,
      fun z => by simp [model, kernel], ae_of_all _ (kernelMass_nonneg χ),
      kscale * (volume disc).toReal, fun x hx => ⟨integrableOn_disc
        (continuous_kernel.comp (continuous_const.sub continuous_id)), ?_⟩⟩
    · have hle : ∀ y ∈ disc, ‖kernelGrad (x - y)‖ ≤ 4 * kscale := by
        intro y hy
        have h := mem_disc_norm_sub_lt hx hy
        have he : Real.exp (-‖x - y‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        have hk := kscale_pos
        simp only [kernelGrad, norm_smul, Real.norm_eq_abs]
        rw [abs_of_nonpos (by have := Real.exp_pos (-‖x - y‖ ^ 2); nlinarith)]
        have hm : Real.exp (-‖x - y‖ ^ 2) * ‖x - y‖ ≤ 1 * 2 :=
          mul_le_mul he h.le (norm_nonneg _) zero_le_one
        nlinarith [mul_le_mul_of_nonneg_left hm hk.le]
      have h2 := setIntegral_mono_on ((integrableOn_disc_vec (f := fun y => kernelGrad (x - y))
        (continuous_kernelGrad.comp (continuous_const.sub continuous_id))).norm)
        (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball hle
      rw [setIntegral_disc_const] at h2
      change ∫ y in disc, ‖kernelGrad (x - y)‖ ≤ _
      linarith
    · have hle : ∀ y ∈ disc, |kernel (x - y)| ≤ kscale := by
        intro y hy
        have hk := kscale_pos
        have he : Real.exp (-‖x - y‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖x - y‖])
        unfold kernel
        rw [abs_of_nonneg (by positivity)]
        nlinarith [Real.exp_pos (-‖x - y‖ ^ 2)]
      have h2 := setIntegral_mono_on ((integrableOn_disc (f := fun y => kernel (x - y))
        (continuous_kernel.comp (continuous_const.sub continuous_id))).abs)
        (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball hle
      rw [setIntegral_disc_const] at h2
      change ∫ y in disc, |kernel (x - y)| ≤ _
      linarith
  · -- A3
    refine ⟨by unfold model; fun_prop, 1, by change χ ^ 2 < 1; nlinarith, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx s
    have := kernelMass_ge χ hx
    simp only [model, iteratedDeriv_two_F] at this ⊢
    nlinarith [sq_nonneg s]
  · -- A4
    refine ⟨2, 1, by simp only [model]; nlinarith, fun s => ?_⟩
    simp only [model, sq_abs]
    nlinarith [sq_nonneg (s ^ 2 - 3)]
  · -- A5
    exact ⟨4 / 3, 32, 12, by norm_num, by norm_num, by norm_num, by norm_num, A5_F⟩
  · -- A6
    refine ⟨contDiff_P.continuous, 1, 1, one_pos, le_rfl, by norm_num, fun s => ⟨by
      simp only [model]; positivity, ?_⟩⟩
    have := P_le_one s
    rw [abs_of_nonneg (by positivity)] at this
    simp only [model, Real.rpow_one]
    linarith [abs_nonneg s]
  · -- A7
    exact ⟨contDiff_P.continuous, 1, P_le_one⟩

theorem B_hypotheses (χ : ℝ) : (model χ).B1 ∧ (model χ).B2 ∧ (model χ).B34 ∧ (model χ).B7 ∧
    (model χ).C4 := by
  refine ⟨Or.inl ⟨kernelGrad, kernelHess, isWeakGradientOn_of_hasFDerivAt hasFDerivAt_kernel
    continuous_kernelGrad univ, fun v => isWeakGradientOn_of_hasFDerivAt
      (hasFDerivAt_kernelGrad_inner v) (continuous_kernelHess v) univ⟩,
    by change ContDiff ℝ 4 (fun s : ℝ => (s ^ 2 - 1) ^ 2 / 4); fun_prop,
    ⟨contDiff_P.of_le le_top, contDiff_P.of_le le_top⟩, ⟨1, P_le_one⟩,
    contDiff_P.of_le le_top, contDiff_P.of_le le_top, ⟨1, P_le_one⟩, ⟨1, P_le_one⟩⟩

theorem isWeakGradientOn_const (c : ℝ) (U : Set E2) :
    IsWeakGradientOn U (fun _ => c) (fun _ => 0) :=
  isWeakGradientOn_of_hasFDerivAt (fun x => by simpa using hasFDerivAt_const c x)
    continuous_const U

instance : IsFiniteMeasure (volume.restrict disc) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

theorem isW1With_const (p : ℝ≥0∞) (c : ℝ) : IsW1With p disc (fun _ => c) (fun _ => 0) :=
  ⟨memLp_const c, isWeakGradientOn_const c disc, memLp_const 0⟩

theorem isW2With_const (c : ℝ) :
    IsW2With 2 disc (fun _ => c) (fun _ => 0) (fun _ _ => 0) :=
  ⟨isW1With_const 2 c, fun v => by simpa using isW1With_const 2 0⟩

theorem zeroNormalGreen : HasZeroNormalDerivGreen disc (fun _ => (0 : E2)) (fun _ _ => 0) := by
  unfold HasZeroNormalDerivGreen laplacian
  intro ζ _
  simp

theorem chemicalPotential_const (χ c d : ℝ) :
    (model χ).chemicalPotential (fun _ => c) (fun _ => d) =
      fun _ => 1 * deriv (model χ).F c - χ * d := by
  funext x
  simp only [Model.chemicalPotential, Model.convolve, Model.kernelMass, integral_mul_const]
  simp only [model]
  ring

theorem compatibleH2 (χ : ℝ) :
    (model χ).IsCompatibleH2 (fun _ => 1 / 2) (fun _ => 1) (fun _ => 0) (fun _ _ => 0)
      (fun _ => 0) (fun _ _ => 0) := by
  refine ⟨isW2With_const _, isW2With_const _, zeroNormalGreen, fun _ => 0, fun _ _ => 0, ?_,
    zeroNormalGreen⟩
  rw [chemicalPotential_const]
  exact isW2With_const _

theorem compatibleWsp (χ s p : ℝ) (hp : 0 < p) :
    (model χ).IsCompatibleWsp discρ s p (fun _ => 1 / 2) (fun _ => 1) (fun _ => 0)
      (fun _ => 0) := by
  have hg : gagliardo 2 s p (fun _ => (0 : E2)) = fun _ => 0 := by
    funext z; simp [gagliardo, Real.zero_rpow hp.ne']
  have hW : ∀ c : ℝ, IsWspWith s p disc (fun _ => c) (fun _ => 0) := fun c =>
    ⟨isW1With_const _ c, by rw [hg]; exact integrableOn_zero⟩
  refine ⟨hW _, hW _, ⟨fun _ => 0, ?_, fun _ => 0, continuousOn_const, ae_of_all _ fun _ => rfl,
    fun x _ => by simp⟩, fun _ => 0, continuousOn_const, ae_of_all _ fun x => by
      change (0 : E2) = (0 : E2) - (model χ).χ • (0 : E2); rw [smul_zero, sub_zero],
    fun x _ => by simp⟩
  rw [chemicalPotential_const]
  exact isWeakGradientOn_const _ _

instance (χ : ℝ) : IsFiniteMeasure (volume.restrict (model χ).Ω) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

instance (χ : ℝ) :
    IsFiniteMeasure (NonlocalCahnHilliardTherapy.cylinder (model χ).Ω (model χ).T) := by
  unfold NonlocalCahnHilliardTherapy.cylinder
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  infer_instance

theorem wspNorm_const_lt_top (c : ℝ) :
    wspNorm (5 / 3) 6 disc (fun _ => c) (fun _ => (0 : E2)) < ⊤ := by
  have h6 : (6 : ℝ) ≠ 0 := by norm_num
  have hg : ∀ z, gagliardo 2 (5 / 3) 6 (fun _ => (0 : E2)) z = 0 := fun z => by
    simp [gagliardo, Real.zero_rpow h6]
  have h1 : ∫⁻ _ in disc, ENNReal.ofReal (|c| ^ (6 : ℝ)) < ⊤ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  unfold wspNorm
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  simp only [norm_zero, Real.zero_rpow h6, ENNReal.ofReal_zero, lintegral_zero, hg, add_zero]
  exact h1.ne

/-- The witness control problem: weights `1`, zero targets, box `0 ≤ u, v ≤ 1`. -/
noncomputable def problem : ControlProblem 2 where
  αΩ := 1
  αQ := 1
  βΩ := 1
  βQ := 1
  αu := 1
  βv := 1
  φΩ := fun _ => 0
  σΩ := fun _ => 0
  φQ := fun _ _ => 0
  σQ := fun _ _ => 0
  uMin := fun _ _ => 0
  uMax := fun _ _ => 1
  vMin := fun _ _ => 0
  vMax := fun _ _ => 1

theorem problem_hypotheses (χ : ℝ) :
    problem.C1 ∧ problem.C2 (model χ) ∧ problem.C3 (model χ) := by
  refine ⟨⟨by simp [problem], by simp [problem], by simp [problem], by simp [problem],
    by simp [problem], by simp [problem], by simp [problem]⟩, ⟨memLp_const 0, memLp_const 0,
    memLp_const 0, memLp_const 0⟩, memLp_top_const _, memLp_top_const _, memLp_top_const _,
    memLp_top_const _, ae_of_all _ fun _ => zero_le_one, ae_of_all _ fun _ => zero_le_one⟩

/-- The data hypotheses of all the wanted theorems hold together for the witness model with
`χ = 0`: domain, A1–A7, B1–B4, B7, C1–C4, bounded controls `u = v = 1/2`, initial data
compatible in `H²`, in `M^{s,p}` for `p = 5 > N + 2`, `ρ = 1`, `s = 2 - 2/p`, and in `M^{5/3,6}`
with finite `W^{5/3,6}` norms. These are hypotheses only; the solution and control witnesses are
`strongSolution_const`, `weakSolution_const`, `maxRegSolution_const`, `linearizedSolution_zero`,
`adjointSolution_zero`, `optimalControl_zero` and `optimalityVI_zero`. -/
theorem wanted_hypotheses_nonvacuous :
    IsC2Domain (model 0).Ω discρ ∧ 0 < (model 0).T ∧ (model 0).StandingHypotheses ∧
      (model 0).B1 ∧ (model 0).B2 ∧ (model 0).B34 ∧ (model 0).B7 ∧ (model 0).C4 ∧
      (model 0).χ = 0 ∧ problem.C1 ∧ problem.C2 (model 0) ∧ problem.C3 (model 0) ∧
      MemLp (uncurry fun (_ : ℝ) (_ : E2) => (1 / 2 : ℝ)) ⊤
        (NonlocalCahnHilliardTherapy.cylinder (model 0).Ω (model 0).T) ∧
      (model 0).IsCompatibleH2 (fun _ => 1 / 2) (fun _ => 1) (fun _ => 0) (fun _ _ => 0)
        (fun _ => 0) (fun _ _ => 0) ∧
      (model 0).IsCompatibleWsp discρ (2 - 2 / 5) 5 (fun _ => 1 / 2) (fun _ => 1) (fun _ => 0)
        (fun _ => 0) ∧
      (model 0).IsCompatibleWsp discρ (5 / 3) 6 (fun _ => 1 / 2) (fun _ => 1) (fun _ => 0)
        (fun _ => 0) ∧
      wspNorm (5 / 3) 6 (model 0).Ω (fun _ => 1 / 2) (fun _ => 0) < ⊤ ∧
      wspNorm (5 / 3) 6 (model 0).Ω (fun _ => 1) (fun _ => 0) < ⊤ := by
  obtain ⟨b1, b2, b34, b7, c4⟩ := B_hypotheses 0
  obtain ⟨c1, c2, c3⟩ := problem_hypotheses 0
  exact ⟨disc_isC2Domain, one_pos, standingHypotheses le_rfl one_pos, b1, b2, b34, b7, c4, rfl,
    c1, c2, c3, memLp_top_const _, compatibleH2 0, compatibleWsp 0 _ 5 (by norm_num),
    compatibleWsp 0 _ 6 (by norm_num), wspNorm_const_lt_top _, wspNorm_const_lt_top _⟩

/-- With chemotaxis `χ = 1/2` the hypotheses of the local maximal-regularity theorem hold too. -/
theorem chemotaxis_hypotheses_nonvacuous :
    (model (1 / 2)).StandingHypotheses ∧ (model (1 / 2)).B1 ∧ (model (1 / 2)).B2 ∧
      (model (1 / 2)).B34 ∧ (model (1 / 2)).χ ≠ 0 ∧
      (model (1 / 2)).IsCompatibleWsp discρ (2 * (1 - 1 / 5)) 5 (fun _ => 1 / 2) (fun _ => 1)
        (fun _ => 0) (fun _ => 0) := by
  obtain ⟨b1, b2, b34, -, -⟩ := B_hypotheses (1 / 2)
  exact ⟨standingHypotheses (by norm_num) (by norm_num), b1, b2, b34,
    by simp [model], compatibleWsp _ _ 5 (by norm_num)⟩

/-- The potential is a genuine double well: `F''(0) < 0`, so A3 needs the kernel mass. -/
theorem F_double_well : iteratedDeriv 2 (model 0).F 0 < 0 := by
  simp only [model, iteratedDeriv_two_F]; norm_num

example : projectBox 0 1 2 = 1 := by norm_num [projectBox]
example : projectBox 0 1 (-1) = 0 := by norm_num [projectBox]
example : projectBox 0 1 (1 / 3) = 1 / 3 := by norm_num [projectBox]

/-- The witness kernel is even, so the non-local operator is symmetric on the disc. -/
theorem kernel_even (z : E2) : (model 0).J (-z) = (model 0).J z := by simp [model, kernel]

theorem lower_bound_admissible :
    uncurry problem.uMin ∈ admissible (NonlocalCahnHilliardTherapy.cylinder (model 0).Ω (model 0).T)
      (uncurry problem.uMin)
      (uncurry problem.uMax) :=
  lower_mem_admissible (memLp_top_const _) (ae_of_all _ fun _ => zero_le_one)

/-! ### Witness solutions and controls -/

/-- The space-time field with constant value `c` and zero derivative fields. -/
noncomputable def constField (c : ℝ) : SpaceTimeField 2 :=
  ⟨fun _ _ => c, fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩

instance (χ τ : ℝ) :
    IsFiniteMeasure (NonlocalCahnHilliardTherapy.cylinder (model χ).Ω τ) := by
  unfold NonlocalCahnHilliardTherapy.cylinder
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) τ)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  infer_instance

theorem integrable_of_continuous_compactSupport {μ : Measure (ℝ × E2)} [IsFiniteMeasure μ]
    {f : ℝ × E2 → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hcs
  exact (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)

theorem integral_deriv_timeTest {τ : ℝ} (hτ : 0 ≤ τ) {θ : ℝ → ℝ} (hθ : IsTimeTest τ θ) :
    ∫ t in Ioo 0 τ, deriv θ t = 0 := by
  have hd : Differentiable ℝ θ := hθ.1.differentiable (by simp)
  have hc : Continuous (deriv θ) := hθ.1.continuous_deriv (by simp)
  have h0 : θ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hθ.2.2 h).1
  have h1 : θ τ = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hθ.2.2 h).2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) (hc.intervalIntegrable 0 τ), h0, h1,
    sub_zero]

/-- `c ζ(x) θ'(t)` is integrable on the cylinder. -/
theorem cylinder_integrable (c : ℝ) {τ : ℝ} {θ : ℝ → ℝ} (hθ : IsTimeTest τ θ) {ζ : E2 → ℝ}
    (hζ : IsTestFunction ζ) :
    Integrable (fun z : ℝ × E2 => c * ζ z.2 * deriv θ z.1)
      (NonlocalCahnHilliardTherapy.cylinder (model 0).Ω τ) := by
  have h1 : Integrable (fun t => c * deriv θ t) (volume.restrict (Ioo 0 τ)) :=
    ((hθ.1.continuous_deriv (by simp)).integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul c
  refine (h1.mul_prod (integrableOn_disc hζ.1.continuous)).congr (ae_of_all _ fun z => ?_)
  change c * deriv θ z.1 * ζ z.2 = c * ζ z.2 * deriv θ z.1
  ring

/-- `∫_{Q_τ} c ζ(x) θ'(t) = 0`: the time integral of `θ'` vanishes. -/
theorem cylinder_integral (c : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {θ : ℝ → ℝ} (hθ : IsTimeTest τ θ)
    (ζ : E2 → ℝ) :
    ∫ z, c * ζ z.2 * deriv θ z.1 ∂(NonlocalCahnHilliardTherapy.cylinder (model 0).Ω τ) = 0 := by
  have e : (fun z : ℝ × E2 => c * ζ z.2 * deriv θ z.1) = fun z => c * deriv θ z.1 * ζ z.2 := by
    funext z; ring
  rw [e]
  unfold NonlocalCahnHilliardTherapy.cylinder
  rw [integral_prod_mul (f := fun t => c * deriv θ t) (g := ζ), integral_const_mul,
    integral_deriv_timeTest hτ hθ, mul_zero, zero_mul]

/-- For `ψ` with compact support in `(0, τ) × ℝ²`, `∫_{Q_τ} c ∂ₜψ = 0`. -/
theorem cylinder_integral_fderiv_time (c : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {ψ : ℝ × E2 → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioo 0 τ ×ˢ univ) :
    ∫ z, c * fderiv ℝ ψ z (1, 0) ∂(NonlocalCahnHilliardTherapy.cylinder (model 0).Ω τ) = 0 := by
  have hd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hc : Continuous fun z => fderiv ℝ ψ z (1, 0) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint : Integrable (fun z => c * fderiv ℝ ψ z (1, 0))
      (NonlocalCahnHilliardTherapy.cylinder (model 0).Ω τ) :=
    (integrable_of_continuous_compactSupport hc (hψ.2.1.fderiv_apply (𝕜 := ℝ) (1, 0))).const_mul c
  have hin : ∀ y : E2, ∫ t in Ioo 0 τ, c * fderiv ℝ ψ (t, y) (1, 0) = 0 := by
    intro y
    have hder : ∀ t, HasDerivAt (fun t => ψ (t, y)) (fderiv ℝ ψ (t, y) (1, 0)) t := fun t =>
      (hd (t, y)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
    have h0 : ψ (0, y) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hψ.2.2 h).1.1
    have h1 : ψ (τ, y) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hψ.2.2 h).1.2
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
        ((hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 τ), h0, h1,
      sub_zero, mul_zero]
  unfold NonlocalCahnHilliardTherapy.cylinder at hint ⊢
  rw [integral_prod_symm _ hint]
  simp only [hin, integral_zero]

/-- Constant fields have zero `L²(0,τ; H¹(Ω)*)` time-derivative norm. -/
theorem timeDerivDualNorm_const (c : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    timeDerivDualNorm (model 0).Ω τ (fun _ _ => c) = 0 := by
  unfold timeDerivDualNorm
  refine le_antisymm (iSup₂_le fun ψ hψ => ?_) zero_le
  rw [cylinder_integral_fderiv_time c hτ hψ]
  simp

theorem T_nonneg : (0 : ℝ) ≤ (model 0).T := zero_le_one

theorem isWeakClass_const (c : ℝ) :
    IsWeakClass (model 0).Ω (model 0).T (fun _ _ => c) (fun _ _ => 0) := by
  refine ⟨memLp_const c, memLp_const 0, ae_of_all _ fun _ => isWeakGradientOn_const c _,
    fun _ _ => memLp_const c, fun t _ => ?_, ?_⟩
  · simp only [sub_self, eLpNorm_zero]
    exact tendsto_const_nhds
  · rw [timeDerivDualNorm_const c T_nonneg]
    exact ENNReal.zero_lt_top

theorem isLinftyL2Class_const (c : ℝ) :
    IsLinftyL2Class (model 0).Ω (model 0).T (fun _ _ => c) (fun _ _ => 0) :=
  ⟨memLp_const c, memLp_const 0, ae_of_all _ fun _ => isWeakGradientOn_const c _,
    (essSup_le_of_ae_le _ (ae_of_all _ fun _ => le_rfl)).trans_lt
      (memLp_const (μ := volume.restrict (model 0).Ω) c).eLpNorm_lt_top⟩

theorem isW2With_const' (p : ℝ≥0∞) (c : ℝ) :
    IsW2With p disc (fun _ => c) (fun _ => 0) (fun _ _ => 0) :=
  ⟨isW1With_const p c, fun v => by simpa using isW1With_const p 0⟩

theorem isWeakTimeDeriv_const (c : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsWeakTimeDeriv (model 0).Ω τ (fun _ _ => c) (fun _ _ => 0) := by
  intro θ hθ ζ hζ _
  refine ⟨cylinder_integrable c hθ hζ, by simp, ?_⟩
  simpa using cylinder_integral c hτ hθ ζ

theorem isStrongClass_const (p : ℝ≥0∞) (c : ℝ) :
    IsStrongClass (model 0).Ω (model 0).T p (constField c) := by
  refine ⟨isWeakTimeDeriv_const c T_nonneg, memLp_const c, memLp_const 0, memLp_const 0,
    fun _ => memLp_const 0, ae_of_all _ fun _ => isW2With_const' p c,
    fun _ _ => isW1With_const p c, fun t _ => ?_, fun _ _ => c, continuousOn_const,
    fun _ _ => EventuallyEq.rfl⟩
  simp only [constField, sub_self, eLpNorm_zero, add_zero]
  exact tendsto_const_nhds

/-- With `χ = 0`, constant fields `φ ≡ a`, `μ ≡ m = F'(a)`, `σ ≡ s` solve the state system on
`(0, τ)` for constant controls balancing the proliferation flux. -/
theorem isStateSolution_const {τ : ℝ} (hτ : 0 ≤ τ) (a m s cu cv : ℝ) (hμ : m = a ^ 3 - a)
    (h1 : (model 0).flux a s m - (model 0).h a * cu = 0)
    (h2 : -(model 0).flux a s m + cv = 0) :
    (model 0).IsStateSolution τ (fun _ _ => cu) (fun _ _ => cv) (fun _ => a) (fun _ => s)
      (fun _ _ => a) (fun _ _ => m) (fun _ _ => s) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) := by
  refine ⟨ae_of_all _ fun _ => ⟨isWeakGradientOn_const a _, isWeakGradientOn_const m _,
    isWeakGradientOn_const s _⟩, ae_of_all _ fun z => ?_, fun θ hθ ζ hζ => ⟨?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · change m = (model 0).chemicalPotential (fun _ => a) (fun _ => s) z.2
    rw [chemicalPotential_const]
    simp only [model, deriv_F, hμ]
    ring
  · refine (cylinder_integrable (-a) hθ hζ).congr (ae_of_all _ fun z => ?_)
    simp only [map_zero, h1, zero_mul, sub_zero, add_zero]
    ring
  · refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (cylinder_integral (-a) hτ hθ ζ)
    simp only [map_zero, h1, zero_mul, sub_zero, add_zero]
    ring
  · refine (cylinder_integrable (-s) hθ hζ).congr (ae_of_all _ fun z => ?_)
    simp only [smul_zero, sub_zero, map_zero, h2, zero_mul, add_zero]
    ring
  · refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (cylinder_integral (-s) hτ hθ ζ)
    simp only [smul_zero, sub_zero, map_zero, h2, zero_mul, add_zero]
    ring
  · simp only [sub_self, eLpNorm_zero]
    exact tendsto_const_nhds
  · simp only [sub_self, eLpNorm_zero]
    exact tendsto_const_nhds

/-- The proliferation flux at the constant state: `P(1/2)(σ - μ) = 11/10` for `σ = 1`,
`μ = -3/8`. -/
theorem flux_const : (model 0).flux (1 / 2) 1 (-3 / 8) = 11 / 10 := by
  norm_num [Model.flux, model]

/-- The constant fields `φ ≡ 1/2`, `μ ≡ F'(1/2) = -3/8`, `σ ≡ 1` with controls `u ≡ 11/8`,
`v ≡ 11/10` (so `P(1/2)(σ - μ) = 11/10 = h(1/2) u`) form a strong solution. -/
theorem strongSolution_const :
    (model 0).IsStrongSolution (fun _ _ => 11 / 8) (fun _ _ => 11 / 10) (fun _ => 1 / 2)
      (fun _ => 1) (constField (1 / 2)) (constField (-3 / 8)) (constField 1) :=
  ⟨isStateSolution_const T_nonneg (1 / 2) (-3 / 8) 1 (11 / 8) (11 / 10) (by norm_num)
      (by rw [flux_const]; norm_num [model]) (by rw [flux_const]; norm_num),
    isStrongClass_const 6 _, isStrongClass_const 6 _, isStrongClass_const 6 _⟩

/-- The same constant fields form a weak solution. -/
theorem weakSolution_const :
    (model 0).IsWeakSolution (fun _ _ => 11 / 8) (fun _ _ => 11 / 10) (fun _ => 1 / 2)
      (fun _ => 1) (fun _ _ => 1 / 2) (fun _ _ => -3 / 8) (fun _ _ => 1) (fun _ _ => 0)
      (fun _ _ => 0) (fun _ _ => 0) :=
  ⟨strongSolution_const.1, isWeakClass_const _, memLp_const _, memLp_const _,
    isWeakClass_const _⟩

theorem weightedCylinder_one (p τ : ℝ) :
    weightedCylinder (model 0).Ω p 1 τ = NonlocalCahnHilliardTherapy.cylinder (model 0).Ω τ := by
  unfold weightedCylinder NonlocalCahnHilliardTherapy.cylinder
  simp only [sub_self, mul_zero, Real.rpow_zero, ENNReal.ofReal_one]
  rw [show (fun _ : ℝ => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]

theorem isMaxRegClass_const (p c : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsMaxRegClass (model 0).Ω p 1 τ (constField c) := by
  unfold IsMaxRegClass
  rw [weightedCylinder_one]
  exact ⟨isWeakTimeDeriv_const c hτ, ae_of_all _ fun _ => isW2With_const' _ c, memLp_const c,
    memLp_const 0, memLp_const 0, fun _ => memLp_const 0⟩

theorem wspNorm_zero (s : ℝ) : wspNorm s 5 (model 0).Ω 0 0 = 0 := by
  have h5 : (5 : ℝ) ≠ 0 := by norm_num
  unfold wspNorm gagliardo
  simp [Real.zero_rpow h5]

/-- The same constant fields form a maximal regular solution for `p = 5`, `ρ = 1`,
`s = 2 - 2/p`. -/
theorem maxRegSolution_const :
    (model 0).IsMaxRegSolution discρ 5 1 (2 - 2 / 5) 1 (fun _ _ => 11 / 8) (fun _ _ => 11 / 10)
      (fun _ => 1 / 2) (fun _ => 1) (constField (1 / 2)) (constField 1) := by
  have hμ : (fun t => (model 0).chemicalPotential ((constField (1 / 2)).val t)
      ((constField 1).val t)) = fun _ _ => (-3 / 8 : ℝ) := by
    funext t x
    simp only [constField]
    rw [chemicalPotential_const]
    simp only [model, deriv_F]
    norm_num
  refine ⟨⟨fun _ _ => 0, fun τ' hτ' => ⟨isMaxRegClass_const 5 _ hτ'.1.le,
    isMaxRegClass_const 5 _ hτ'.1.le, ?_⟩⟩, fun t _ => compatibleWsp 0 _ 5 (by norm_num),
    fun t _ => ?_, EventuallyEq.rfl, EventuallyEq.rfl⟩
  · rw [hμ]
    exact isStateSolution_const hτ'.1.le (1 / 2) (-3 / 8) 1 (11 / 8) (11 / 10) (by norm_num)
      (by rw [flux_const]; norm_num [model]) (by rw [flux_const]; norm_num)
  · simp only [constField, sub_self, wspNorm_zero, add_zero]
    exact tendsto_const_nhds

/-- The norms of the constant solution fields are finite. -/
theorem norms_const_lt_top (c : ℝ) :
    strongNorm (model 0).Ω (model 0).T 6 (constField c) < ⊤ ∧
      yNorm (model 0).Ω (model 0).T (constField c) < ⊤ ∧
      weakNorm (model 0).Ω (model 0).T (fun _ _ => c) (fun _ _ => 0) < ⊤ ∧
      linftyL2Norm (model 0).Ω (model 0).T (fun _ _ => c) (fun _ _ => 0) < ⊤ ∧
      h2Norm (model 0).Ω (fun _ => c) (fun _ => 0) (fun _ _ => 0) < ⊤ := by
  have hQ : ∀ (q : ℝ≥0∞) (d : ℝ), eLpNorm (fun _ : ℝ × E2 => d) q
      (NonlocalCahnHilliardTherapy.cylinder (model 0).Ω (model 0).T) < ⊤ := fun q d =>
    (memLp_const d).eLpNorm_lt_top
  have hQv : ∀ q : ℝ≥0∞, eLpNorm (fun _ : ℝ × E2 => (0 : E2)) q
      (NonlocalCahnHilliardTherapy.cylinder (model 0).Ω (model 0).T) < ⊤ := fun q =>
    (memLp_const 0).eLpNorm_lt_top
  have hΩ : ∀ (q : ℝ≥0∞) (d : ℝ), eLpNorm (fun _ : E2 => d) q (volume.restrict (model 0).Ω) < ⊤ :=
    fun q d => (memLp_const d).eLpNorm_lt_top
  have hΩv : ∀ q : ℝ≥0∞, eLpNorm (fun _ : E2 => (0 : E2)) q (volume.restrict (model 0).Ω) < ⊤ :=
    fun q => (memLp_const 0).eLpNorm_lt_top
  have hsup : ∀ q : ℝ≥0∞, (⨆ t ∈ Icc 0 (model 0).T, eLpNorm ((constField c).val t) q
      (volume.restrict (model 0).Ω) + eLpNorm ((constField c).grad t) q
        (volume.restrict (model 0).Ω)) < ⊤ := fun q =>
    (iSup₂_le fun _ _ => le_rfl).trans_lt (ENNReal.add_lt_top.2 ⟨hΩ q c, hΩv q⟩)
  refine ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
      ⟨ENNReal.add_lt_top.2 ⟨hQ 6 c, hQ 6 0⟩, hsup 6⟩, hQv 6⟩,
      ENNReal.sum_lt_top.2 fun _ _ => hQv 6⟩,
    ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
      ⟨ENNReal.add_lt_top.2 ⟨hQ 2 c, hQ 2 0⟩,
        (essSup_le_of_ae_le _ (ae_of_all _ fun _ => le_rfl)).trans_lt
          (ENNReal.add_lt_top.2 ⟨hΩ 2 c, hΩv 2⟩)⟩, hQv 2⟩,
      ENNReal.sum_lt_top.2 fun _ _ => hQv 2⟩,
    ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
      ⟨by rw [timeDerivDualNorm_const c T_nonneg]; exact ENNReal.zero_lt_top,
        (iSup₂_le fun _ _ => le_rfl).trans_lt (hΩ 2 c)⟩, hQ 2 c⟩, hQv 2⟩,
    ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
      ⟨(essSup_le_of_ae_le _ (ae_of_all _ fun _ => le_rfl)).trans_lt (hΩ 2 c), hQ 2 c⟩, hQv 2⟩,
    ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hΩ 2 c, hΩv 2⟩,
      ENNReal.sum_lt_top.2 fun _ _ => hΩv 2⟩⟩

/-- The difference of two constant fields is the constant field of the difference. -/
theorem constField_sub (a b : ℝ) : (constField a).sub (constField b) = constField (a - b) := by
  unfold SpaceTimeField.sub constField
  congr 1 <;> ext <;> simp

/-- The strong norm of the difference of two constant fields is finite. -/
theorem strongNorm_sub_const_lt_top (a b : ℝ) :
    strongNorm (model 0).Ω (model 0).T 6 ((constField a).sub (constField b)) < ⊤ := by
  rw [constField_sub]
  exact (norms_const_lt_top _).1

/-- The `L²(0,τ; H¹(Ω))` norm of a smooth compactly supported function is finite. -/
theorem testNormL2H1_lt_top {ψ : ℝ × E2 → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hcs : HasCompactSupport ψ) : testNormL2H1 (model 0).Ω (model 0).T ψ < ⊤ := by
  have hc : Continuous fun z => ‖(fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ E2)‖ :=
    ((hψ.continuous_fderiv (by simp)).clm_comp continuous_const).norm
  have hs : HasCompactSupport fun z => ‖(fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ E2)‖ :=
    (hcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℝ × E2 →L[ℝ] ℝ =>
      ‖L.comp (ContinuousLinearMap.inr ℝ ℝ E2)‖) (by simp)
  obtain ⟨C1, hC1⟩ := hψ.continuous.bounded_above_of_compact_support hcs
  obtain ⟨C2, hC2⟩ := hc.bounded_above_of_compact_support hs
  exact ENNReal.add_lt_top.2
    ⟨(MemLp.of_bound hψ.continuous.aestronglyMeasurable C1 (ae_of_all _ hC1)).eLpNorm_lt_top,
      (MemLp.of_bound hc.aestronglyMeasurable C2 (ae_of_all _ hC2)).eLpNorm_lt_top⟩

/-- With `du = dv = 0` the zero fields solve the linearised system around the constant state. -/
theorem linearizedSolution_zero :
    (model 0).IsLinearizedSolution (fun _ _ => 11 / 8) (fun _ _ => 1 / 2) (fun _ _ => -3 / 8)
      (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨isWeakClass_const 0, isLinftyL2Class_const 0, isWeakClass_const 0,
    ae_of_all _ fun z => ?_, fun θ _ ζ _ => ?_, ?_, ?_⟩
  · simp [Model.convolve]
  · simp
  · simp only [eLpNorm_fun_zero]
    exact tendsto_const_nhds
  · simp only [eLpNorm_fun_zero]
    exact tendsto_const_nhds

/-- A constant kernel is admissible: it is radial and non-increasing, and all its derivatives
vanish. -/
theorem isAdmissibleKernel_const (c : ℝ) : Model.IsAdmissibleKernel (fun _ : E2 => c) := by
  refine ⟨⟨fun _ => 0, isWeakGradientOn_const c univ⟩, contDiffOn_const, fun _ => c,
    fun _ _ _ _ _ => le_rfl, fun _ _ => rfl, ⟨1, one_pos, Or.inl ?_, Or.inl ?_⟩, 1, one_pos,
    fun x _ => ?_⟩
  · simp only [deriv_const']
    exact monotoneOn_const
  · simp only [deriv_const', zero_div]
    exact monotoneOn_const
  · rw [iteratedFDeriv_const_of_ne (by norm_num : (3 : ℕ) ≠ 0)]
    simp only [Pi.zero_apply, norm_zero]
    positivity

/-- The kernel `‖x‖²` grows with the radius, so it is not admissible. -/
theorem not_isAdmissibleKernel_normSq : ¬ Model.IsAdmissibleKernel (fun x : E2 => ‖x‖ ^ 2) := by
  rintro ⟨-, -, J₀, hanti, hrad, -⟩
  have he : ‖(EuclideanSpace.single 0 1 : E2)‖ = 1 := by simp
  have h1 : (1 : ℝ) = J₀ 1 := by
    have := hrad (EuclideanSpace.single 0 1) fun h => by simp [h] at he
    simpa only [he, one_pow] using this
  have h2 : (4 : ℝ) = J₀ 2 := by
    have := hrad ((2 : ℝ) • EuclideanSpace.single 0 1) fun h => by
      have := congrArg norm h
      norm_num [norm_smul, he] at this
    norm_num [norm_smul, he] at this
    exact this
  have := hanti (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) (by norm_num)
  linarith

/-! ### Adjoint system and optimal control -/

theorem norm_kernelGrad_le (z : E2) : ‖kernelGrad z‖ ≤ 2 * kscale := by
  have hk := kscale_pos
  have hr : ‖z‖ ≤ Real.exp (‖z‖ ^ 2) := by
    have := Real.add_one_le_exp (‖z‖ ^ 2)
    nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]
  have he : Real.exp (-‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h1 : Real.exp (-‖z‖ ^ 2) * ‖z‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le).trans he.le
  simp only [kernelGrad, norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonpos (by have := Real.exp_pos (-‖z‖ ^ 2); nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * kscale)]

/-- Differentiation under the integral sign: `∇(J ∗ g)(x) = ∫_Ω g(y) ∇J(x - y) dy`. -/
theorem hasFDerivAt_kernelConv {g : E2 → ℝ} (hg : Continuous g) (x : E2) :
    HasFDerivAt (fun x => ∫ y in disc, kernel (x - y) * g y)
      (innerSL ℝ (∫ y in disc, g y • kernelGrad (x - y))) x := by
  obtain ⟨Cg, hCg⟩ := (isCompact_closedBall (0 : E2) 1).exists_bound_of_continuousOn
    hg.continuousOn
  have hb : ∀ᵐ y ∂(volume.restrict disc), ‖g y‖ ≤ Cg := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hCg y (ball_subset_closedBall hy)
  have hsub : ∀ x' : E2, Continuous fun y : E2 => x' - y := fun x' =>
    continuous_const.sub continuous_id
  have hgi : Integrable (fun y => g y • kernelGrad (x - y)) (volume.restrict disc) :=
    integrableOn_disc_vec (hg.smul (continuous_kernelGrad.comp (hsub x)))
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict disc)
    (F := fun x y => kernel (x - y) * g y)
    (F' := fun x y => g y • innerSL ℝ (kernelGrad (x - y))) (x₀ := x)
    (bound := fun _ => Cg * (2 * kscale)) Filter.univ_mem
    (Eventually.of_forall fun x' =>
      ((continuous_kernel.comp (hsub x')).mul hg).aestronglyMeasurable)
    (integrableOn_disc ((continuous_kernel.comp (hsub x)).mul hg))
    ((hg.smul ((innerSL ℝ).continuous.comp
      (continuous_kernelGrad.comp (hsub x)))).aestronglyMeasurable)
    (by
      filter_upwards [hb] with y hy x' _
      rw [norm_smul, innerSL_apply_norm]
      exact mul_le_mul hy (norm_kernelGrad_le _) (norm_nonneg _) ((norm_nonneg _).trans hy))
    (integrable_const _)
    (ae_of_all _ fun y x' _ => by
      have hk : HasFDerivAt (fun x => kernel (x - y)) (innerSL ℝ (kernelGrad (x' - y))) x' := by
        refine ((hasFDerivAt_kernel (x' - y)).comp x'
          ((hasFDerivAt_id x').sub_const y)).congr_fderiv ?_
        ext v
        simp
      exact (hk.mul_const (g y)).congr_fderiv (by ext v; simp))
  refine key.congr_fderiv ?_
  rw [← (innerSL ℝ).integral_comp_comm hgi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change g y • innerSL ℝ (kernelGrad (x - y)) = innerSL ℝ (g y • kernelGrad (x - y))
  ext v
  simp

theorem continuous_kernelConvGrad {g : E2 → ℝ} (hg : Continuous g) :
    Continuous fun x => ∫ y in disc, g y • kernelGrad (x - y) := by
  obtain ⟨Cg, hCg⟩ := (isCompact_closedBall (0 : E2) 1).exists_bound_of_continuousOn
    hg.continuousOn
  refine continuous_of_dominated (bound := fun _ => Cg * (2 * kscale))
    (fun x => (hg.smul (continuous_kernelGrad.comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (fun x => ?_) (integrable_const _)
    (ae_of_all _ fun y => by
      have h : Continuous fun x : E2 => kernelGrad (x - y) :=
        continuous_kernelGrad.comp (continuous_id.sub continuous_const)
      exact (continuous_const : Continuous fun _ : E2 => g y).smul h)
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  rw [norm_smul]
  exact mul_le_mul (hCg y (ball_subset_closedBall hy)) (norm_kernelGrad_le _) (norm_nonneg _)
    ((norm_nonneg _).trans (hCg y (ball_subset_closedBall hy)))

/-- The gradient of a test function, as a vector field. -/
noncomputable def gradOf (w : E2 → ℝ) (x : E2) : E2 :=
  (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ w x)

theorem hasFDerivAt_gradOf {w : E2 → ℝ} (hw : IsTestFunction w) (x : E2) :
    HasFDerivAt w (innerSL ℝ (gradOf w x)) x :=
  (hw.1.differentiable (by simp) x).hasFDerivAt.congr_fderiv
    (by ext v; simp [gradOf, InnerProductSpace.toDual_symm_apply])

/-- At `φ̄ ≡ 1/2` (where `F''(1/2) = -1/4`) the adjoint weight is
`(-1/4 + a) w - J ∗ w`. -/
theorem adjointWeight_half (w : E2 → ℝ) :
    (model 0).adjointWeight (fun _ => 1 / 2) w = fun x =>
      (-1 / 4 + ∫ y in disc, kernel (x - y) * 1) * w x - ∫ y in disc, kernel (x - y) * w y := by
  funext x
  simp only [Model.adjointWeight, Model.kernelMass, Model.convolve, mul_one, model,
    iteratedDeriv_two_F]
  ring

/-- On constants the non-local terms of the adjoint weight cancel:
`z_c = F''(1/2) c = -c/4`. -/
theorem adjointWeight_half_const (c : ℝ) (x : E2) :
    (model 0).adjointWeight (fun _ => 1 / 2) (fun _ => c) x = -c / 4 := by
  rw [adjointWeight_half]
  simp only [integral_mul_const, mul_one]
  ring

/-- The gradient of the adjoint weight at `φ̄ ≡ 1/2`. -/
noncomputable def adjGrad (w : E2 → ℝ) (x : E2) : E2 :=
  w x • (∫ y in disc, (fun _ => (1 : ℝ)) y • kernelGrad (x - y)) +
    (-1 / 4 + ∫ y in disc, kernel (x - y) * 1) • gradOf w x -
    ∫ y in disc, w y • kernelGrad (x - y)

theorem hasFDerivAt_adjointWeight_half {w : E2 → ℝ} (hw : IsTestFunction w) (x : E2) :
    HasFDerivAt ((model 0).adjointWeight (fun _ => 1 / 2) w) (innerSL ℝ (adjGrad w x)) x := by
  rw [adjointWeight_half]
  have h1 := hasFDerivAt_kernelConv (g := fun _ => (1 : ℝ)) continuous_const x
  have h2 := hasFDerivAt_kernelConv hw.1.continuous x
  refine (((h1.const_add (-1 / 4)).mul (hasFDerivAt_gradOf hw x)).sub h2).congr_fderiv ?_
  ext v
  simp only [adjGrad, sub_apply, add_apply, smul_apply, innerSL_apply_apply, inner_add_left,
    inner_sub_left,
    real_inner_smul_left, smul_eq_mul]
  ring

theorem continuous_adjGrad {w : E2 → ℝ} (hw : IsTestFunction w) : Continuous (adjGrad w) := by
  have hK1 : Continuous fun x => ∫ y in disc, kernel (x - y) * 1 :=
    continuous_iff_continuousAt.2 fun x =>
      (hasFDerivAt_kernelConv (g := fun _ => (1 : ℝ)) continuous_const x).continuousAt
  have hG : Continuous (gradOf w) := by
    unfold gradOf
    exact (InnerProductSpace.toDual ℝ E2).symm.continuous.comp
      (hw.1.continuous_fderiv (by simp))
  exact ((hw.1.continuous.smul (continuous_kernelConvGrad continuous_const)).add
    ((continuous_const.add hK1).smul hG)).sub (continuous_kernelConvGrad hw.1.continuous)

/-- The control problem with control costs only: `α_Ω = α_Q = β_Ω = β_Q = 0`, `α_u = β_v = 1`,
zero targets and box `0 ≤ u, v ≤ 1`. -/
noncomputable def controlCostProblem : ControlProblem 2 where
  αΩ := 0
  αQ := 0
  βΩ := 0
  βQ := 0
  αu := 1
  βv := 1
  φΩ := fun _ => 0
  σΩ := fun _ => 0
  φQ := fun _ _ => 0
  σQ := fun _ _ => 0
  uMin := fun _ _ => 0
  uMax := fun _ _ => 1
  vMin := fun _ _ => 0
  vMax := fun _ _ => 1

theorem controlCostProblem_C1 : controlCostProblem.C1 :=
  ⟨by simp [controlCostProblem], by simp [controlCostProblem], by simp [controlCostProblem],
    by simp [controlCostProblem], by simp [controlCostProblem], by simp [controlCostProblem],
    by simp [controlCostProblem]⟩

/-- With no tracking terms, `p = r = 0` solve the adjoint system around the constant state
`(1/2, -3/8, -3/8)` with control `ū = 0`. -/
theorem adjointSolution_zero :
    controlCostProblem.IsAdjointSolution (model 0) (fun _ _ => 0) (fun _ _ => 1 / 2)
      (fun _ _ => -3 / 8) (fun _ _ => -3 / 8) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) := by
  refine ⟨isWeakClass_const 0, isWeakClass_const 0, fun w hw => ⟨fun _ => adjGrad w,
    ae_of_all _ fun _ => isWeakGradientOn_of_hasFDerivAt (hasFDerivAt_adjointWeight_half hw)
      (continuous_adjGrad hw) _, fun θ _ => ?_⟩, fun θ _ w _ => ?_,
    ae_of_all _ fun x => ?_, ae_of_all _ fun x => ?_⟩ <;>
  simp [controlCostProblem]

theorem zero_mem_Uad : (fun _ _ => (0 : ℝ)) ∈ controlCostProblem.Uad (model 0) :=
  ⟨memLp_top_const 0, ae_of_all _ fun _ => ⟨le_rfl, zero_le_one⟩⟩

theorem zero_mem_Vad : (fun _ _ => (0 : ℝ)) ∈ controlCostProblem.Vad (model 0) :=
  ⟨memLp_top_const 0, ae_of_all _ fun _ => ⟨le_rfl, zero_le_one⟩⟩

/-- The constant control `u ≡ 2` violates the box `u ≤ 1`. -/
theorem two_not_mem_Uad : (fun _ _ => (2 : ℝ)) ∉ controlCostProblem.Uad (model 0) := by
  rintro ⟨-, h⟩
  have hne : NonlocalCahnHilliardTherapy.cylinder (model 0).Ω (model 0).T ≠ 0 := by
    intro h0
    have := congrArg (fun μ : Measure (ℝ × E2) => μ univ) h0
    simp only [NonlocalCahnHilliardTherapy.cylinder, ← univ_prod_univ, Measure.prod_prod,
      Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply, mul_eq_zero] at this
    rcases this with h1 | h1
    · simp [model] at h1
    · exact (measure_ball_pos volume (0 : E2) one_pos).ne' h1
  have : (ae (NonlocalCahnHilliardTherapy.cylinder (model 0).Ω (model 0).T)).NeBot :=
    ae_neBot.2 hne
  obtain ⟨z, hz⟩ := h.exists
  have h2 : (2 : ℝ) ≤ 1 := hz.2
  norm_num at h2

/-- The control-cost of the zero controls is `0`. -/
theorem cost_zero :
    controlCostProblem.cost (model 0) (fun _ _ => 1 / 2) (fun _ _ => -3 / 8) (fun _ _ => 0)
      (fun _ _ => 0) = 0 := by
  simp [ControlProblem.cost, controlCostProblem]

/-- The constant state `(1/2, -3/8, -3/8)` with initial data `(1/2, -3/8)` is a strong solution
for `u = v = 0`. -/
theorem strongSolution_zeroControl :
    (model 0).IsStrongSolution (fun _ _ => 0) (fun _ _ => 0) (fun _ => 1 / 2) (fun _ => -3 / 8)
      (constField (1 / 2)) (constField (-3 / 8)) (constField (-3 / 8)) :=
  ⟨isStateSolution_const T_nonneg (1 / 2) (-3 / 8) (-3 / 8) 0 0 (by norm_num)
      (by norm_num [Model.flux, model]) (by norm_num [Model.flux, model]),
    isStrongClass_const 6 _, isStrongClass_const 6 _, isStrongClass_const 6 _⟩

/-- The zero controls are optimal: their cost is `0`, and every cost is nonnegative. -/
theorem optimalControl_zero :
    controlCostProblem.IsOptimalControl (model 0) (fun _ => 1 / 2) (fun _ => -3 / 8)
      (fun _ _ => 0) (fun _ _ => 0) (constField (1 / 2)) (constField (-3 / 8))
      (constField (-3 / 8)) :=
  ⟨zero_mem_Uad, zero_mem_Vad, strongSolution_zeroControl, fun u _ v _ φ _ σ _ => by
    rw [show controlCostProblem.cost (model 0) (constField (1 / 2)).val
      (constField (-3 / 8)).val (fun _ _ => 0) (fun _ _ => 0) = 0 from cost_zero]
    exact controlCostProblem.cost_nonneg (model 0) controlCostProblem_C1 _ _ _ _⟩

/-- The zero controls with the zero adjoint state satisfy the variational inequality (5.34). -/
theorem optimalityVI_zero :
    controlCostProblem.OptimalityVI (model 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1 / 2)
      (fun _ _ => 0) (fun _ _ => 0) := by
  intro u _ v _
  simp [controlCostProblem]

end DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

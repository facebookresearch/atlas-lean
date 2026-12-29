/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWeakSolutionBoundedHolder

import DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardTherapy
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for boundedness and Hölder continuity of weak solutions of the non-local tumour model

The tests apply
`WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.weak_solution_bounded_holder`
to `model N`, on the unit ball of `ℝᴺ` for `N = 2` and `N = 3`, with `T = A = B = 1`, `χ = 0`, a
constant kernel of mass `2`, the double-well potential `F(s) = (s² - 1)² / 4` and
`P(s) = h(s) = 1 / (1 + s²)`.

* `isC2Domain_ball`, `standingHypotheses_model`, `b7_model`, `memLp_controls`: the hypotheses of
  the theorem hold. The kernel mass is `2` (`kernelMass_model`) and `F''(0) < 0`, so A3 holds only
  because of the non-local term.
* `isWeakSolution_model`: `φ(t, x) = σ(t, x) = t`, `μ(t, x) = t³ - t` is a weak solution with
  initial data `0` for the bounded controls `controlU`, `controlV`.
* `exists_bound`: one constant bounds all weak solutions for these controls and initial data, and
  this constant is at least `1` because of the explicit solution.
* `exists_holder_half`: the Hölder estimate on `[1/2, 1]`, with a constant that is at least `1/3`
  because of the explicit solution.
* `exists_continuousOn_representatives`: for all data in the theorem, every weak solution has
  representatives of `φ` and `σ` that are continuous on `[δ, T] × closure Ω`.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWeakSolutionBoundedHolder

open MeasureTheory Set Filter Topology Function Metric
open scoped ENNReal
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy
open WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted
  (weak_solution_bounded_holder)

local notation "ℝ^" N:max => EuclideanSpace ℝ (Fin N)

variable {N : ℕ}

/-! ### The model and its hypotheses -/

/-- The model on the unit ball of `ℝᴺ` with `T = A = B = 1`, `χ = 0`, the constant kernel
`2 / |Ω|`, the double-well potential `(s² - 1)² / 4` and `P(s) = h(s) = 1 / (1 + s²)`. -/
noncomputable def model (N : ℕ) : Model N where
  Ω := ball 0 1
  T := 1
  A := 1
  B := 1
  χ := 0
  J := fun _ => 2 / (volume (ball (0 : ℝ^N) 1)).toReal
  F := fun s => (s ^ 2 - 1) ^ 2 / 4
  P := fun s => 1 / (1 + s ^ 2)
  h := fun s => 1 / (1 + s ^ 2)

/-- The unit ball is a bounded connected `C²` domain with defining function `‖x‖² - 1`. -/
theorem isC2Domain_ball (N : ℕ) : IsC2Domain (model N).Ω (fun x => ‖x‖ ^ 2 - 1) := by
  refine ⟨(convex_ball (0 : ℝ^N) 1).isConnected (nonempty_ball.2 one_pos), isBounded_ball,
    (contDiff_norm_sq ℝ).sub contDiff_const, ?_, fun x hx h => ?_⟩
  · ext x
    simp only [model, mem_ball, dist_zero_right, Set.mem_ofPred_eq]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  · have hd : HasFDerivAt (fun x : ℝ^N => ‖x‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
    rw [hd.fderiv] at h
    have h1 := congrArg (fun L : (ℝ^N) →L[ℝ] ℝ => L x) h
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at h1
    linarith

private theorem setIntegral_kernel (N : ℕ) :
    ∫ _ in ball (0 : ℝ^N) 1, 2 / (volume (ball (0 : ℝ^N) 1)).toReal = 2 := by
  have h : 0 < (volume (ball (0 : ℝ^N) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_div_cancel₀ _ h.ne']

/-- The kernel mass is `a(x) = 2` at every point. -/
theorem kernelMass_model (x : ℝ^N) : (model N).kernelMass x = 2 := setIntegral_kernel N

private theorem isWeakGradientOn_const (c : ℝ) (U : Set (ℝ^N)) :
    IsWeakGradientOn U (fun _ => c) (fun _ => 0) :=
  isWeakGradientOn_of_hasFDerivAt (fun x => by simpa using hasFDerivAt_const c x)
    continuous_const U

/-- The model satisfies A1–A7; in A3, `F''(s) + a(x) = 3 s² + 1 ≥ 1`. -/
theorem standingHypotheses_model (N : ℕ) : (model N).StandingHypotheses := by
  have hP := NonlocalCahnHilliardTherapy.contDiff_P.continuous
  have hP1 := NonlocalCahnHilliardTherapy.P_le_one
  have hJ : 0 ≤ 2 / (volume (ball (0 : ℝ^N) 1)).toReal := by positivity
  refine ⟨⟨one_pos, one_pos, le_rfl⟩, ⟨⟨fun _ => 0, isWeakGradientOn_const _ _, 0, fun x _ =>
    ⟨integrableOn_zero, by simp⟩⟩, fun _ => rfl, ae_of_all _ fun x => ?_, 2, fun x _ =>
    ⟨integrableOn_const measure_ball_lt_top.ne, ?_⟩⟩, ⟨?_, 1, ?_, ae_of_all _ fun x s => ?_⟩,
    ⟨2, 1, ?_, fun s => ?_⟩, ⟨4 / 3, 32, 12, by norm_num, by norm_num, by norm_num, by norm_num,
      NonlocalCahnHilliardTherapy.A5_F⟩, ⟨hP, 1, 1, one_pos, le_rfl, by norm_num,
      fun s => ⟨?_, ?_⟩⟩, ⟨hP, 1, hP1⟩⟩
  · rw [kernelMass_model]
    exact two_pos.le
  · simp only [model, abs_of_nonneg hJ]
    exact (setIntegral_kernel N).le
  · unfold model
    fun_prop
  · norm_num [model]
  · rw [kernelMass_model]
    simp only [model, NonlocalCahnHilliardTherapy.iteratedDeriv_two_F]
    nlinarith [sq_nonneg s]
  · norm_num [model]
  · simp only [model, sq_abs]
    nlinarith [sq_nonneg (s ^ 2 - 3)]
  · simp only [model]
    positivity
  · simp only [model, Real.rpow_one]
    linarith [abs_nonneg s, (le_abs_self _).trans (hP1 s)]

/-- The proliferation function of the model is bounded. -/
private theorem b7_model (N : ℕ) : (model N).B7 :=
  (NonlocalCahnHilliardTherapy.B_hypotheses 0).2.2.2.1

/-- `F''(0) < 0`, so that `A F'' ≥ c₀ > 0` fails without the non-local term. -/
example : iteratedDeriv 2 (model N).F 0 < 0 := by
  simp only [model, NonlocalCahnHilliardTherapy.iteratedDeriv_two_F]
  norm_num

/-! ### An explicit weak solution -/

/-- The therapy control `u(t, x) = 2 t - t³ - (1 + t²)`. -/
def controlU (N : ℕ) (t : ℝ) (_ : ℝ^N) : ℝ := 2 * t - t ^ 3 - (1 + t ^ 2)

/-- The nutrient control `v(t, x) = 1 + (2 t - t³) / (1 + t²)`. -/
noncomputable def controlV (N : ℕ) (t : ℝ) (_ : ℝ^N) : ℝ := 1 + (2 * t - t ^ 3) / (1 + t ^ 2)

private instance : IsFiniteMeasure (volume.restrict (ball (0 : ℝ^N) 1)) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

private instance : IsFiniteMeasure (cylinder (ball (0 : ℝ^N) 1) 1) := by
  unfold cylinder
  infer_instance

/-- Continuous functions are in every `Lᵖ` space of the cylinder over the unit ball. -/
private theorem memLp_cylinder {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    {f : ℝ × (ℝ^N) → F} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (cylinder (ball 0 1) 1) := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : ℝ^N) 1)).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  rw [cylinder, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with z hz
  exact hC z ⟨Ioo_subset_Icc_self hz.1, ball_subset_closedBall hz.2⟩

/-- The controls are bounded on the cylinder. -/
theorem memLp_controls (N : ℕ) :
    MemLp (uncurry (controlU N)) ⊤ (cylinder (model N).Ω (model N).T) ∧
      MemLp (uncurry (controlV N)) ⊤ (cylinder (model N).Ω (model N).T) := by
  constructor
  · exact memLp_cylinder (by unfold controlU uncurry; fun_prop) ⊤
  · refine memLp_cylinder ?_ ⊤
    unfold controlV uncurry
    fun_prop (disch := intro z; positivity)

/-- Integration by parts in time against `t`: `∫ (t ∂ₜψ + ψ) = 0` if `ψ = 0` at `t = 1`. -/
private theorem integral_time_by_parts {ψ ψ' : ℝ × (ℝ^N) → ℝ} (hψ : Continuous ψ)
    (hψ' : Continuous ψ') (hd : ∀ t x, HasDerivAt (fun t => ψ (t, x)) (ψ' (t, x)) t)
    (h1 : ∀ x, ψ (1, x) = 0) :
    ∫ z, (z.1 * ψ' z + ψ z) ∂(cylinder (ball (0 : ℝ^N) 1) 1) = 0 := by
  have hc : Continuous fun z : ℝ × (ℝ^N) => z.1 * ψ' z + ψ z := by fun_prop
  have hint := memLp_one_iff_integrable.1 (memLp_cylinder hc 1)
  have hin : ∀ x : ℝ^N, ∫ t in Ioo (0 : ℝ) 1, (t * ψ' (t, x) + ψ (t, x)) = 0 := by
    intro x
    have hcx : Continuous fun t : ℝ => t * ψ' (t, x) + ψ (t, x) := by fun_prop
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t * ψ (t, x))
        (fun t _ => ?_) (hcx.intervalIntegrable 0 1), h1]
    · simp
    · have h := (hasDerivAt_id' t).fun_mul (hd t x)
      rwa [one_mul, add_comm] at h
  unfold cylinder at hint ⊢
  rw [integral_prod_symm _ hint]
  simp only [hin, integral_zero]

/-- The time derivative of `(t, x) ↦ t` has finite `L²(0, 1; H¹(Ω)*)` norm. -/
private theorem timeDerivDualNorm_time_lt_top :
    timeDerivDualNorm (ball (0 : ℝ^N) 1) 1 (fun t _ => t) < ⊤ := by
  refine lt_of_le_of_lt (iSup₂_le fun ψ hψ => ENNReal.div_le_of_le_mul ?_)
    (ENNReal.rpow_lt_top_of_nonneg (y := 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
      (by norm_num) (measure_ne_top (cylinder (ball (0 : ℝ^N) 1) 1) univ))
  have hc := hψ.1.continuous
  have hc' : Continuous fun z => fderiv ℝ ψ z (1, 0) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_time_by_parts hc hc'
    (fun t x => (hψ.1.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)))
    fun x => image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hψ.2.2 h).1.2
  rw [integral_add (memLp_one_iff_integrable.1 (memLp_cylinder (by fun_prop) 1))
    (memLp_one_iff_integrable.1 (memLp_cylinder hc 1))] at h
  rw [eq_neg_of_add_eq_zero_left h, abs_neg, ← Real.eNorm_eq_ofReal_abs, mul_comm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm hc.aestronglyMeasurable]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 2) (by norm_num)
    hc.aestronglyMeasurable).trans ?_
  unfold testNormL2H1
  gcongr
  exact le_self_add

private theorem tendsto_eLpNorm_time (t : ℝ) : Tendsto (fun s : ℝ =>
    eLpNorm (fun _ : ℝ^N => s - t) 2 (volume.restrict (ball (0 : ℝ^N) 1))) (𝓝 t) (𝓝 0) := by
  simp only [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top]
  have h : Tendsto (fun s : ℝ => ‖s - t‖ₑ) (𝓝 t) (𝓝 0) := by
    have h := (continuous_eNorm.comp (continuous_id.sub continuous_const)).tendsto (x := t)
      (f := fun s : ℝ => ‖s - t‖ₑ)
    simpa using h
  simpa using ENNReal.Tendsto.mul_const h (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by simp)
    (measure_ne_top (volume.restrict (ball (0 : ℝ^N) 1)) univ)))

/-- The field `(t, x) ↦ t` with gradient `0` is in the weak class. -/
private theorem isWeakClass_time :
    IsWeakClass (ball (0 : ℝ^N) 1) 1 (fun t _ => t) (fun _ _ => 0) :=
  ⟨memLp_cylinder continuous_fst 2, memLp_cylinder continuous_const 2,
    ae_of_all _ fun t => isWeakGradientOn_const t _, fun t _ => memLp_const t,
    fun t _ => (tendsto_eLpNorm_time t).mono_left nhdsWithin_le_nhds,
    timeDerivDualNorm_time_lt_top⟩

/-- The variational form of `∂ₜ f = 1` for `f(t, x) = t`. -/
private theorem time_equation {θ : ℝ → ℝ} (hθ : IsTimeTest 1 θ) {ζ : (ℝ^N) → ℝ}
    (hζ : IsTestFunction ζ) :
    Integrable (fun z : ℝ × ℝ^N => -(z.1 * ζ z.2 * deriv θ z.1) + (0 - 1 * ζ z.2) * θ z.1)
        (cylinder (ball 0 1) 1) ∧
      ∫ z, (-(z.1 * ζ z.2 * deriv θ z.1) + (0 - 1 * ζ z.2) * θ z.1)
        ∂(cylinder (ball (0 : ℝ^N) 1) 1) = 0 := by
  have hθc := hθ.1.continuous
  have hθ' : Continuous (deriv θ) := hθ.1.continuous_deriv (by simp)
  have hζc := hζ.1.continuous
  refine ⟨memLp_one_iff_integrable.1 (memLp_cylinder (by fun_prop) 1), ?_⟩
  have h := integral_time_by_parts (N := N) (ψ := fun z => θ z.1 * ζ z.2)
    (ψ' := fun z => deriv θ z.1 * ζ z.2) (by fun_prop) (by fun_prop)
    (fun t x => (hθ.1.differentiable (by simp) t).hasDerivAt.mul_const (ζ x))
    fun x => by
      rw [image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hθ.2.2 h).2, zero_mul]
  rw [← neg_eq_zero, ← integral_neg]
  refine Eq.trans ?_ h
  congr 1 with z
  ring

/-- **Non-vacuity.** `φ(t, x) = σ(t, x) = t` and `μ(t, x) = F'(t) = t³ - t`, with zero gradients,
form a weak solution for the controls `controlU`, `controlV` and zero initial data. -/
theorem isWeakSolution_model (N : ℕ) :
    (model N).IsWeakSolution (controlU N) (controlV N) (fun _ => 0) (fun _ => 0)
      (fun t _ => t) (fun t _ => t ^ 3 - t) (fun t _ => t)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  have e1 : ∀ (t : ℝ) (x : ℝ^N),
      (model N).flux t t (t ^ 3 - t) - (model N).h t * controlU N t x = 1 := fun t x => by
    have : 1 + t ^ 2 ≠ 0 := by positivity
    simp only [Model.flux, model, controlU]
    field_simp
    ring
  have e2 : ∀ (t : ℝ) (x : ℝ^N),
      -(model N).flux t t (t ^ 3 - t) + controlV N t x = 1 := fun t x => by
    simp only [Model.flux, model, controlV]
    ring
  have h0 : ∀ t : ℝ, (fun _ : ℝ^N => t) - (fun _ => (0 : ℝ)) = fun _ => t - 0 := fun _ => rfl
  refine ⟨⟨ae_of_all _ fun t => ⟨isWeakGradientOn_const _ _, isWeakGradientOn_const _ _,
    isWeakGradientOn_const _ _⟩, ae_of_all _ fun z => ?_, fun θ hθ ζ hζ => ?_, ?_, ?_⟩,
    isWeakClass_time, memLp_cylinder (by unfold uncurry; fun_prop) 2,
    memLp_cylinder continuous_const 2, isWeakClass_time⟩
  · simp only [Model.chemicalPotential, Model.convolve, integral_mul_const]
    change _ = _ + _ * _ * _ - _ * ((model N).kernelMass z.2 * _) - _
    simp only [model, NonlocalCahnHilliardTherapy.deriv_F]
    ring
  · simp only [e1, e2, map_zero, smul_zero, sub_self (0 : ℝ^N)]
    exact ⟨(time_equation hθ hζ).1, (time_equation hθ hζ).2, time_equation hθ hζ⟩
  · simp only [h0]
    exact (tendsto_eLpNorm_time 0).mono_left nhdsWithin_le_nhds
  · simp only [h0]
    exact (tendsto_eLpNorm_time 0).mono_left nhdsWithin_le_nhds

/-! ### The theorem on the model -/

/-- A property of almost every `t ∈ (0, 1)` and `x` in the unit ball holds for some
`t ∈ (a, b)` and almost every `x`. -/
private theorem exists_time_of_ae {p : ℝ × (ℝ^N) → Prop} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (h : ∀ᵐ z ∂(cylinder (ball (0 : ℝ^N) 1) 1), p z) :
    ∃ t ∈ Ioo a b, ∀ᵐ x ∂(volume.restrict (ball (0 : ℝ^N) 1)), p (t, x) := by
  have h1 := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl)
    (Measure.ae_ae_of_ae_prod h)
  have : (ae (volume.restrict (Ioo a b))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]
    linarith
  exact ((ae_restrict_mem measurableSet_Ioo).and h1).exists

private instance : (ae (volume.restrict (ball (0 : ℝ^N) 1))).NeBot := by
  rw [ae_neBot, Ne, Measure.restrict_eq_zero]
  exact (measure_ball_pos volume 0 one_pos).ne'

/-- One constant bounds `φ` and `σ` for every weak solution of the model with the controls
`controlU`, `controlV` and zero initial data. It is at least `1`, since `φ(t, x) = t` occurs. -/
theorem exists_bound (hN : N = 2 ∨ N = 3) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ (φ μ σ : ℝ → (ℝ^N) → ℝ) (Dφ Dμ Dσ : ℝ → (ℝ^N) → ℝ^N),
      (model N).IsWeakSolution (controlU N) (controlV N) (fun _ => 0) (fun _ => 0)
        φ μ σ Dφ Dμ Dσ →
      ∀ᵐ z ∂(cylinder (ball 0 1) 1), |φ z.1 z.2| ≤ C₀ ∧ |σ z.1 z.2| ≤ C₀ := by
  obtain ⟨C₀, hC⟩ := (weak_solution_bounded_holder (model N) _ hN (isC2Domain_ball N) one_pos
    (standingHypotheses_model N) (b7_model N) rfl (memLp_controls N).1 (memLp_controls N).2
    MemLp.zero' MemLp.zero').1
  refine ⟨C₀, le_of_not_gt fun h => ?_, hC⟩
  obtain ⟨t, ht, hx⟩ := exists_time_of_ae (le_max_right C₀ 0) (max_lt h one_pos) le_rfl
    (hC _ _ _ _ _ _ (isWeakSolution_model N))
  obtain ⟨x, hx⟩ := hx.exists
  linarith [le_max_left C₀ 0, ht.1, le_abs_self t, hx.1]

/-- The Hölder estimate on `[1/2, 1]` for every weak solution of the model with the controls
`controlU`, `controlV` and zero initial data. The constant is at least `1/3`, since
`φ(t, x) = σ(t, x) = t` occurs. -/
theorem exists_holder_half (hN : N = 2 ∨ N = 3) : ∃ C β : ℝ, 1 / 3 ≤ C ∧ 0 < β ∧ β < 1 ∧
    ∀ (φ μ σ : ℝ → (ℝ^N) → ℝ) (Dφ Dμ Dσ : ℝ → (ℝ^N) → ℝ^N),
      (model N).IsWeakSolution (controlU N) (controlV N) (fun _ => 0) (fun _ => 0)
        φ μ σ Dφ Dμ Dσ →
      ∃ φ' σ' : ℝ → (ℝ^N) → ℝ,
        (∀ᵐ z ∂(cylinder (ball 0 1) 1), φ' z.1 z.2 = φ z.1 z.2 ∧ σ' z.1 z.2 = σ z.1 z.2) ∧
        ∀ t ∈ Icc (1 / 2) 1, ∀ s ∈ Icc (1 / 2) 1,
          ∀ x ∈ closure (ball 0 1), ∀ y ∈ closure (ball 0 1),
          |φ' t x - φ' s y| + |σ' t x - σ' s y| ≤ C * (‖x - y‖ ^ β + |t - s| ^ (β / 2)) := by
  obtain ⟨C, β, hβ, hβ1, hC⟩ := (weak_solution_bounded_holder (model N) _ hN (isC2Domain_ball N)
    one_pos (standingHypotheses_model N) (b7_model N) rfl (memLp_controls N).1
    (memLp_controls N).2 MemLp.zero' MemLp.zero').2 (1 / 2) one_half_pos one_half_lt_one
  refine ⟨C, β, ?_, hβ, hβ1, hC⟩
  obtain ⟨φ', σ', hae, hH⟩ := hC _ _ _ _ _ _ (isWeakSolution_model N)
  obtain ⟨t, ht, hx⟩ := exists_time_of_ae (a := 5 / 6) (by norm_num) (by norm_num) le_rfl hae
  obtain ⟨s, hs, hy⟩ := exists_time_of_ae (a := 1 / 2) (b := 2 / 3) (by norm_num) (by norm_num)
    (by norm_num) hae
  obtain ⟨x, ⟨hx, hy⟩, hxΩ⟩ :=
    ((hx.and hy).and (ae_restrict_mem measurableSet_ball)).exists
  have h := hH t ⟨by linarith [ht.1], ht.2.le⟩ s
    ⟨hs.1.le, (by linarith [hs.2] : s ≤ 1)⟩ x (subset_closure hxΩ) x (subset_closure hxΩ)
  simp only [hx.1, hx.2, hy.1, hy.2, sub_self, norm_zero, Real.zero_rpow hβ.ne', zero_add] at h
  have hr0 := Real.rpow_nonneg (abs_nonneg (t - s)) (β / 2)
  have hr1 : |t - s| ^ (β / 2) ≤ 1 := Real.rpow_le_one (abs_nonneg _)
    (abs_le.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩) (by linarith)
  have hts : 1 / 6 < |t - s| := lt_of_lt_of_le (by linarith [ht.1, hs.2]) (le_abs_self _)
  by_contra! hC3
  nlinarith

/-- The bound for `N = 2`. -/
example := exists_bound (N := 2) (Or.inl rfl)

/-- The bound for `N = 3`. -/
example := exists_bound (N := 3) (Or.inr rfl)

/-- The Hölder estimate for `N = 2`. -/
example := exists_holder_half (N := 2) (Or.inl rfl)

/-- The Hölder estimate for `N = 3`. -/
example := exists_holder_half (N := 3) (Or.inr rfl)

/-! ### A corollary for general data -/

private theorem continuousOn_of_holder {K : Set ℝ} {D : Set (ℝ^N)} {f : ℝ → (ℝ^N) → ℝ} {C β : ℝ}
    (hβ : 0 < β) (h : ∀ t ∈ K, ∀ s ∈ K, ∀ x ∈ D, ∀ y ∈ D,
      |f t x - f s y| ≤ C * (‖x - y‖ ^ β + |t - s| ^ (β / 2))) :
    ContinuousOn (uncurry f) (K ×ˢ D) := by
  intro z hz
  have hc : Continuous fun w : ℝ × (ℝ^N) =>
      C * (‖w.2 - z.2‖ ^ β + |w.1 - z.1| ^ (β / 2)) :=
    continuous_const.mul (((continuous_snd.sub continuous_const).norm.rpow_const
      fun _ => Or.inr hβ.le).add ((continuous_fst.sub continuous_const).abs.rpow_const
      fun _ => Or.inr (half_pos hβ).le))
  have h0 := hc.tendsto z
  simp only [sub_self, norm_zero, abs_zero, Real.zero_rpow hβ.ne',
    Real.zero_rpow (half_pos hβ).ne', add_zero, mul_zero] at h0
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) ?_ (h0.mono_left nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact h w.1 hw.1 z.1 hz.1 w.2 hw.2 z.2 hz.2

/-- For all data that satisfy the hypotheses of the theorem and every `δ ∈ (0, T)`, every weak
solution agrees a.e. on `Q_T` with functions `φ'`, `σ'` that are continuous on
`[δ, T] × closure Ω`. -/
theorem exists_continuousOn_representatives (M : Model N) (ρΩ : (ℝ^N) → ℝ)
    (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain M.Ω ρΩ) (hM : M.StandingHypotheses) (hB7 : M.B7)
    (hχ : M.χ = 0) {u v : ℝ → (ℝ^N) → ℝ}
    (hu : MemLp (uncurry u) ⊤ (cylinder M.Ω M.T)) (hv : MemLp (uncurry v) ⊤ (cylinder M.Ω M.T))
    {φ₀ σ₀ : (ℝ^N) → ℝ} (hφ₀ : MemLp φ₀ ⊤ (volume.restrict M.Ω))
    (hσ₀ : MemLp σ₀ ⊤ (volume.restrict M.Ω)) {δ : ℝ} (hδ : 0 < δ) (hδT : δ < M.T)
    {φ μ σ : ℝ → (ℝ^N) → ℝ} {Dφ Dμ Dσ : ℝ → (ℝ^N) → ℝ^N}
    (hsol : M.IsWeakSolution u v φ₀ σ₀ φ μ σ Dφ Dμ Dσ) :
    ∃ φ' σ' : ℝ → (ℝ^N) → ℝ,
      (∀ᵐ z ∂(cylinder M.Ω M.T), φ' z.1 z.2 = φ z.1 z.2 ∧ σ' z.1 z.2 = σ z.1 z.2) ∧
      ContinuousOn (uncurry φ') (Icc δ M.T ×ˢ closure M.Ω) ∧
      ContinuousOn (uncurry σ') (Icc δ M.T ×ˢ closure M.Ω) := by
  obtain ⟨C, β, hβ, -, h⟩ := (weak_solution_bounded_holder M ρΩ hN hΩ (hδ.trans hδT) hM hB7 hχ
    hu hv hφ₀ hσ₀).2 δ hδ hδT
  obtain ⟨φ', σ', hae, hH⟩ := h φ μ σ Dφ Dμ Dσ hsol
  exact ⟨φ', σ', hae,
    continuousOn_of_holder hβ fun t ht s hs x hx y hy =>
      (le_add_of_nonneg_right (abs_nonneg _)).trans (hH t ht s hs x hx y hy),
    continuousOn_of_holder hβ fun t ht s hs x hx y hy =>
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hH t ht s hs x hx y hy)⟩

end DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWeakSolutionBoundedHolder

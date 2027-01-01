/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.WeakEntropyTumor
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Tests for the existence of weak entropy solutions of a non-isothermal tumour model

The theorem `exists_weakEntropySolution` is applied on the ball of volume one of `ℝ³` and for every
`T > 0` to `β(r) = r³ + r`, `λ = 2`, the double-well potential `F(r) = (r² - 1)² / 4 + 1` and the
initial data `φ₀ = x₀`, `θ₀ = exp x₀` and `σ₀` the indicator function of the half-space `x₀ > 0`.

* `hasSmoothBoundary_ball`, `volume_ballOne`: the hypotheses on the domain.
* `coord_mem_sobolevGraph`: `x₀` with the gradient `e₀` is an element of `H1`.
* `exists_solution_ball`: existence for these data.
* `phase_mass_balance`, `nutrient_mass_balance`: the mass balances of `φ` and `σ`, integrated over
  `(0, T)`, for every weak entropy solution.
* `entropy_balance_le`, `initial_entropy_le`: for every weak entropy solution, the time mean of the
  total entropy `∫ log θ + φ` is at least the initial entropy.
* `exists_solution_ball_balances`: these balances for the solution on the ball.
-/

namespace DomainsTest.Biology.WeakEntropyTumor

open MeasureTheory Set Metric
open scoped ContDiff ENNReal
open WantedExt.Biology.WeakEntropyTumorWanted

/-! ### The domain -/

/-- The coordinate `x ↦ xᵢ` as a continuous linear functional on `ℝ³`. -/
noncomputable def coordMap (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i

/-- Every ball of `ℝ³` about the origin has a smooth boundary. At a boundary point `x`, let `A` be
the reflection with `A x = r e₀`; the chart `y ↦ A y + (r² - ‖y‖² - (A y)₀) e₀` on the half-space
`(A y)₀ > 0` replaces the coordinate of `y` along `x` by `r² - ‖y‖²`. -/
theorem hasSmoothBoundary_ball {r : ℝ} (hr : 0 < r) : HasSmoothBoundary (ball (0 : Space) r) := by
  intro x hx
  rw [frontier_ball (0 : Space) hr.ne', mem_sphere_zero_iff_norm] at hx
  set b : Space := EuclideanSpace.single 0 1 with hb
  have hb0 : b 0 = 1 := by simp [hb]
  have hbn : ‖b‖ = 1 := by simp [hb]
  have hbi : ∀ y : Space, inner ℝ y b = y 0 := fun y => by
    simp [hb, EuclideanSpace.inner_single_right]
  have hadd : ∀ (y : Space) (c : ℝ), (y + c • b) 0 = y 0 + c := fun y c => by simp [hb0]
  have hnorm : ∀ (y : Space) (c : ℝ), ‖y + c • b‖ ^ 2 = ‖y‖ ^ 2 + 2 * c * y 0 + c ^ 2 :=
    fun y c => by
      rw [norm_add_sq_real, real_inner_smul_right, hbi, norm_smul, hbn, mul_one, Real.norm_eq_abs,
        sq_abs]
      ring
  obtain ⟨A, hA⟩ : ∃ A : Space ≃ₗᵢ[ℝ] Space, A x = r • b :=
    ⟨_, Submodule.reflection_sub (by rw [hx, norm_smul, hbn, mul_one, Real.norm_of_nonneg hr.le])⟩
  have hc0 : ContDiff ℝ ∞ fun y : Space => y 0 := (coordMap 0).contDiff
  have hcn : ContDiff ℝ ∞ fun y : Space => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  have hcA : ContDiff ℝ ∞ A := A.contDiff
  let f : Space → Space := fun y => A y + (r ^ 2 - ‖y‖ ^ 2 - A y 0) • b
  let g : Space → Space := fun w =>
    A.symm (w + (√(r ^ 2 - w 0 - ‖w‖ ^ 2 + w 0 ^ 2) - w 0) • b)
  have hf0 : ∀ y, f y 0 = r ^ 2 - ‖y‖ ^ 2 := fun y => by
    simp only [f, hadd]
    ring
  have hfs : ∀ y, r ^ 2 - f y 0 - ‖f y‖ ^ 2 + f y 0 ^ 2 = A y 0 ^ 2 := fun y => by
    rw [hf0]
    simp only [f, hnorm, A.norm_map]
    ring
  have hcf : ContDiff ℝ ∞ f :=
    hcA.add (((contDiff_const.sub hcn).sub (hc0.comp hcA)).smul contDiff_const)
  have hrad : ContDiff ℝ ∞ fun w : Space => r ^ 2 - w 0 - ‖w‖ ^ 2 + w 0 ^ 2 :=
    ((contDiff_const.sub hc0).sub hcn).add (hc0.pow 2)
  have hcg : ContDiffOn ℝ ∞ g {w | 0 < r ^ 2 - w 0 - ‖w‖ ^ 2 + w 0 ^ 2} :=
    A.symm.contDiff.comp_contDiffOn (contDiffOn_id.add
      (((hrad.contDiffOn.sqrt fun w (hw : 0 < _) => hw.ne').sub hc0.contDiffOn).smul
        contDiffOn_const))
  have hAg : ∀ w, A (g w) = w + (√(r ^ 2 - w 0 - ‖w‖ ^ 2 + w 0 ^ 2) - w 0) • b :=
    fun w => A.apply_symm_apply _
  have hAg0 : ∀ w, A (g w) 0 = √(r ^ 2 - w 0 - ‖w‖ ^ 2 + w 0 ^ 2) := fun w => by
    rw [hAg, hadd]
    ring
  let e : OpenPartialHomeomorph Space Space :=
    { toFun := f
      invFun := g
      source := {y | 0 < A y 0}
      target := {w | 0 < r ^ 2 - w 0 - ‖w‖ ^ 2 + w 0 ^ 2}
      map_source' := fun y hy => by
        rw [mem_ofPred_eq] at hy
        rw [mem_ofPred_eq, hfs]
        positivity
      map_target' := fun w hw => by
        rw [mem_ofPred_eq, hAg0]
        exact Real.sqrt_pos.2 hw
      left_inv' := fun y hy => by
        rw [mem_ofPred_eq] at hy
        change A.symm _ = y
        rw [hfs, Real.sqrt_sq hy.le, hf0, A.symm_apply_eq]
        change A y + _ + _ = _
        module
      right_inv' := fun w (hw : 0 < _) => by
        have h1 : ‖g w‖ ^ 2 = r ^ 2 - w 0 := by
          rw [← A.norm_map, hAg, hnorm]
          linear_combination Real.sq_sqrt hw.le
        change A (g w) + (r ^ 2 - ‖g w‖ ^ 2 - A (g w) 0) • b = w
        rw [hAg0, h1, hAg]
        module
      open_source := isOpen_lt continuous_const (hc0.comp hcA).continuous
      open_target := isOpen_lt continuous_const hrad.continuous
      continuousOn_toFun := hcf.continuous.continuousOn
      continuousOn_invFun := hcg.continuousOn }
  refine ⟨e, ?_, hcf.contDiffOn, hcg, ?_, fun y _ => ?_⟩
  · change 0 < A x 0
    rw [hA]
    simpa [hb0] using hr
  · change f x 0 = 0
    rw [hf0, hx, sub_self]
  · change y ∈ ball (0 : Space) r ↔ 0 < f y 0
    rw [hf0, mem_ball_zero_iff, sub_pos, pow_lt_pow_iff_left₀ (norm_nonneg y) hr.le two_ne_zero]

/-- The radius `(3 / (4π))^(1/3)` of the ball of volume one. -/
noncomputable def radius : ℝ := (3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)

/-- The ball of volume one about the origin of `ℝ³`. -/
noncomputable def ballOne : Set Space := ball 0 radius

/-- The radius of the ball of volume one is positive. -/
theorem radius_pos : 0 < radius := by
  have := Real.pi_pos
  unfold radius
  positivity

/-- The ball of radius `(3 / (4π))^(1/3)` has volume one. -/
theorem volume_ballOne : volume ballOne = 1 := by
  have hp := Real.pi_pos
  have h3 : radius ^ 3 = 3 / (4 * Real.pi) := by
    rw [radius, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [ballOne, EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow radius_pos.le, h3,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_eq_one]
  field_simp

/-! ### The data -/

/-- Lebesgue measure on the ball of volume one. -/
local notation "ν" => spatialMeasure ballOne

/-- Lebesgue measure on the ball of volume one is finite. -/
instance : IsFiniteMeasure ν :=
  ⟨by rw [spatialMeasure, Measure.restrict_apply_univ, volume_ballOne]; simp⟩

/-- The radius of the ball of volume one is less than one. -/
theorem radius_lt_one : radius < 1 := by
  refine Real.rpow_lt_one (by positivity) ?_ (by norm_num)
  rw [div_lt_one (by positivity)]
  linarith [Real.pi_gt_three]

/-- The first coordinate is bounded by one on the ball of volume one. -/
theorem abs_coord_le {x : Space} (hx : x ∈ ballOne) : |x 0| ≤ 1 :=
  (PiLp.norm_apply_le x 0).trans ((mem_ball_zero_iff.1 hx).trans radius_lt_one).le

/-- The first coordinate is square integrable on the ball of volume one. -/
theorem memLp_coord : MemLp (fun x : Space => x 0) 2 ν :=
  .of_bound (by fun_prop) 1 ((ae_restrict_mem isOpen_ball.measurableSet).mono
    fun _ hx => abs_coord_le hx)

/-- The pair of the coordinate `x₀` and its constant gradient `e₀` lies in the graph of the weak
gradient. -/
theorem coord_mem_sobolevGraph :
    ((memLp_coord.toLp _, fun i : Fin 3 => (memLp_const (if i = 0 then (1 : ℝ) else 0)).toLp _) :
      GradientGraph ballOne) ∈ sobolevGraph ballOne := by
  simp only [sobolevGraph, Submodule.mem_iInf]
  rintro f ⟨hfc, hfs, hfΩ⟩ hf i hdf
  rw [LinearMap.mem_ker]
  change inner ℝ (hdf.toLp _) (memLp_coord.toLp _) + inner ℝ (hf.toLp f)
    ((memLp_const (if i = 0 then (1 : ℝ) else 0)).toLp _) = 0
  have hfd : ∀ x, x ∉ ballOne → spatialDeriv i f x = 0 := fun x hx => by
    rw [spatialDeriv, image_eq_zero_of_notMem_tsupport
      fun h => hx (hfΩ (tsupport_fderiv_subset ℝ h))]
    rfl
  have hc : ∀ x : Space, fderiv ℝ (fun x : Space => x 0) x (EuclideanSpace.single i 1) =
      if i = 0 then 1 else 0 := fun x => by
    have h : HasFDerivAt (fun x : Space => x 0) _ x := (coordMap 0).hasFDerivAt
    simp [h.fderiv, coordMap, eq_comm]
  have h1 : inner ℝ (hdf.toLp _) (memLp_coord.toLp _) = ∫ x, x 0 * spatialDeriv i f x := by
    rw [L2.inner_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ballOne)
      (f := fun x => x 0 * spatialDeriv i f x) fun x hx => by rw [hfd x hx, mul_zero]]
    refine integral_congr_ae ?_
    filter_upwards [hdf.coeFn_toLp, memLp_coord.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
    simp
  have h2 : inner ℝ (hf.toLp f) ((memLp_const (if i = 0 then (1 : ℝ) else 0)).toLp _) =
      ∫ x, (if i = 0 then 1 else 0) * f x := by
    rw [L2.inner_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ballOne)
      (f := fun x => (if i = 0 then 1 else 0) * f x) fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hfΩ h), mul_zero]]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, (memLp_const (μ := ν) (p := 2)
      (if i = 0 then (1 : ℝ) else 0)).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
    simp
  have hcs : HasCompactSupport fun x => fderiv ℝ f x (EuclideanSpace.single i 1) :=
    (hfs.fderiv ℝ).comp_left (g := fun L : Space →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl
  rw [h1, h2]
  unfold spatialDeriv
  have hf2 : Continuous fun x => fderiv ℝ f x (EuclideanSpace.single i 1) :=
    (hfc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfc' : Continuous f := hfc.continuous
  have hx0 : Continuous fun x : Space => x 0 := by fun_prop
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := fun x : Space => x 0)
    (g := f) (v := EuclideanSpace.single i 1) ?_ ?_ ?_ (fun x _ => by fun_prop)
    (fun x _ => (hfc.differentiable (by simp)) x)]
  · simp only [hc, neg_add_cancel]
  · simp only [hc]
    exact (hfc'.integrable_of_hasCompactSupport hfs).const_mul _
  · exact (hx0.mul hf2).integrable_of_hasCompactSupport hcs.mul_left
  · exact (hx0.mul hfc').integrable_of_hasCompactSupport hfs.mul_left

/-- The initial phase field: the class of the coordinate `x₀` with its gradient `e₀`. -/
noncomputable def initialPhase : H1 ballOne := ⟨_, coord_mem_sobolevGraph⟩

/-- The initial phase field is almost everywhere the coordinate `x₀`. -/
theorem initialPhase_ae : valueMap ballOne initialPhase =ᵐ[ν] fun x => x 0 :=
  memLp_coord.coeFn_toLp

/-- The half-space `x₀ > 0` is measurable. -/
theorem measurableSet_halfSpace : MeasurableSet {x : Space | 0 < x 0} :=
  measurableSet_lt measurable_const (by fun_prop)

/-- The initial nutrient: the class of the indicator function of the half-space `x₀ > 0`. -/
noncomputable def initialNutrient : SpatialL2 ballOne :=
  indicatorConstLp 2 measurableSet_halfSpace (measure_ne_top _ _) 1

/-- The interpolation function `h(r) = χ((1 + r) / 2)`, for the smooth transition `χ` from `0` on
`(-∞, 0]` to `1` on `[1, ∞)`. -/
noncomputable def ramp (r : ℝ) : ℝ := Real.smoothTransition ((1 + r) / 2)

/-- The interpolation function vanishes on `(-∞, -1]`. -/
theorem ramp_eq_zero {r : ℝ} (hr : r ≤ -1) : ramp r = 0 :=
  Real.smoothTransition.zero_of_nonpos (x := (1 + r) / 2) (by linarith)

/-- The interpolation function is one on `[1, ∞)`. -/
theorem ramp_eq_one {r : ℝ} (hr : 1 ≤ r) : ramp r = 1 :=
  Real.smoothTransition.one_of_one_le (x := (1 + r) / 2) (by linarith)

/-- The potential `F(r) = (r² - 1)² / 4 + 1` satisfies `F'(r) = β(r) - λ r` for `β(r) = r³ + r` and
`λ = 2`. -/
theorem hasDerivAt_potential (r : ℝ) :
    HasDerivAt (fun r : ℝ => (r ^ 2 - 1) ^ 2 / 4 + 1) (r ^ 3 + r - 2 * r) r := by
  have h := ((((hasDerivAt_id r).pow 2).sub_const 1).pow 2).div_const 4 |>.add_const 1
  refine h.congr_deriv ?_
  simp
  ring

/-- Integrals over the ball of volume one are invariant under `x ↦ -x`. -/
theorem integral_ball_neg (f : Space → ℝ) :
    (∫ x, f (-x) ∂ν) = ∫ x, f x ∂ν := by
  have hB : MeasurableSet ballOne := isOpen_ball.measurableSet
  rw [spatialMeasure, ← integral_indicator hB, ← integral_indicator hB,
    ← integral_neg_eq_self (ballOne.indicator f)]
  congr with x
  simp [ballOne, indicator]

/-- The integral of the first coordinate over the ball of volume one vanishes. -/
theorem integral_coord : (∫ x, x 0 ∂ν) = 0 := by
  have h := integral_ball_neg fun x => x 0
  simp only [PiLp.neg_apply, integral_neg] at h
  linarith

/-- The total mass of the initial phase field is zero. -/
theorem integral_initialPhase : (∫ x, valueMap ballOne initialPhase x ∂ν) = 0 :=
  (integral_congr_ae initialPhase_ae).trans integral_coord

/-- The initial nutrient has mass `1/2`; as an indicator function it is not constant. -/
theorem integral_initialNutrient : (∫ x, initialNutrient x ∂ν) = 1 / 2 := by
  set g : Space → ℝ := {x : Space | 0 < x 0}.indicator fun _ => 1 with hg
  have hi : Integrable g ν := (integrable_const 1).indicator measurableSet_halfSpace
  have h0 : ∀ᵐ x ∂ν, x 0 ≠ 0 := by
    refine ae_restrict_of_ae (measure_mono_null (fun x hx => ?_) (Measure.addHaar_submodule volume
      (coordMap 0).ker fun h => ?_))
    · simpa [coordMap] using hx
    · have h1 : EuclideanSpace.single 0 1 ∈ (coordMap 0).ker := h ▸ trivial
      simp [coordMap] at h1
  have h1 : (∫ x, g (-x) - 1 / 2 ∂ν) = ∫ x, -(g x - 1 / 2) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [h0] with x hx
    rcases hx.lt_or_gt with h | h <;> norm_num [hg, indicator, h, h.not_gt]
  rw [integral_ball_neg fun x => g x - 1 / 2, integral_neg, integral_sub hi
    (integrable_const _)] at h1
  have h2 : (∫ _, (1 / 2 : ℝ) ∂ν) = 1 / 2 := by
    simp [spatialMeasure, Measure.real, volume_ballOne]
  rw [initialNutrient, integral_congr_ae indicatorConstLp_coeFn]
  linarith

/-! ### Existence -/

/-- On the ball of volume one and for every `T > 0` there is a weak entropy solution with `P = 2`,
`A = B = C = 1`, `σ_B = 1/2`, `λ = 2`, `q = 5/2`, `β(r) = r³ + r`, the interpolation `ramp`,
`φ₀ = x₀`, `θ₀ = exp x₀` and `σ₀` the indicator function of `x₀ > 0`. -/
theorem exists_solution_ball {T : ℝ} (hT : 0 < T) :
    ∃ φ μ θ σ : SobolevField ballOne T,
      IsWeakEntropySolution ballOne T 2 1 1 1 (1 / 2) 2 (5 / 2) (fun r => r ^ 3 + r) ramp
        initialPhase (fun x => Real.exp (x 0)) initialNutrient φ μ θ σ := by
  have hball : ∀ᵐ x ∂ν, x ∈ ballOne :=
    ae_restrict_mem isOpen_ball.measurableSet
  refine exists_weakEntropySolution ballOne isOpen_ball isBounded_ball
    (hasSmoothBoundary_ball radius_pos) volume_ballOne 2 1 1 1 (1 / 2) 2 (5 / 2) 4 1 (-1)
    (fun r => (r ^ 2 - 1) ^ 2 / 4 + 1) _ _ two_pos one_pos one_pos one_pos (by norm_num)
    zero_le_two (fun r => by positivity) hasDerivAt_potential ?_ (by norm_num) four_pos one_pos
    (fun r => ?_) (fun r => ?_) ?_ ?_ (ramp_eq_zero le_rfl)
    (fun r => ramp_eq_one) le_rfl (fun r hr => (ramp_eq_zero hr).trans (ramp_eq_zero le_rfl).symm)
    (by norm_num) _ _ _ ?_
    (ae_of_all _ fun x => Real.exp_pos _) ?_ ?_ ?_ T hT
  · exact (Odd.strictMono_pow (by decide)).monotone.add monotone_id
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (r ^ 2 - r - 2), sq_nonneg (r ^ 2 + r - 2),
      sq_nonneg (r - 1), sq_nonneg (r + 1), sq_nonneg (r ^ 2 - 2)]
  · have h1 : r ^ 3 + r = r * (r ^ 2 + 1) := by ring
    rw [h1, abs_mul, abs_of_pos (by positivity : 0 < r ^ 2 + 1)]
    nlinarith [abs_nonneg r, mul_nonneg (abs_nonneg r) (sq_nonneg r)]
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const 2)
  · exact fun r s hrs => Real.smoothTransition.monotone (by linarith)
  · refine Integrable.congr (f := fun x : Space => (x 0 ^ 2 - 1) ^ 2 / 4 + 1)
      ((MemLp.of_bound (p := 1) (by fun_prop) 2 (hball.mono fun x hx => ?_)).integrable le_rfl) ?_
    · have h1 := abs_le.1 (abs_coord_le hx)
      have h2 : x 0 ^ 2 ≤ 1 := by nlinarith
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (x 0)]
    · filter_upwards [initialPhase_ae] with x hx
      rw [hx]
  · refine (MemLp.of_bound (p := 1) (by fun_prop) (Real.exp 1) (hball.mono fun x hx => ?_)
      ).integrable le_rfl
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (abs_le.1 (abs_coord_le hx)).2
  · simpa using memLp_coord.integrable one_le_two
  · filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := ν)
      (hs := measurableSet_halfSpace) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with x hx
    rw [initialNutrient, hx]
    exact ⟨indicator_nonneg (fun _ _ => zero_le_one) x,
      indicator_le_self' (fun _ _ => zero_le_one) x⟩

/-! ### Consequences for every weak entropy solution -/

/-- The time weight `(t, x) ↦ T - t`. -/
def timeWeight (T : ℝ) (z : ℝ × Space) : ℝ := T - z.1

/-- The weight `(t, x) ↦ T - t` has time derivative `-1` and does not see any flux. -/
theorem timeWeight_derivs (T : ℝ) (z : ℝ × Space) : testTimeDeriv (timeWeight T) z = -1 ∧
    ∀ J : Fin 3 → ℝ × Space → ℝ, fluxTest J (timeWeight T) z = 0 := by
  have h : HasFDerivAt (timeWeight T) _ z := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_sub T
  simp [testTimeDeriv, fluxTest, h.fderiv]

/-- The function `(t, x) ↦ T - t` is an admissible test function on every cylinder. -/
theorem isTerminalTest_timeWeight (Ω : Set Space) (T : ℝ) :
    IsTerminalTest Ω T (timeWeight T) :=
  ⟨contDiff_const.sub contDiff_fst, fun _ _ => sub_self T⟩

/-- At time `0` the weight `(t, x) ↦ T - t` is the constant `T`. -/
theorem integral_mul_timeWeight (Ω : Set Space) (T : ℝ) (f : Space → ℝ) :
    (∫ x, f x * timeWeight T (0, x) ∂spatialMeasure Ω) = T * ∫ x, f x ∂spatialMeasure Ω := by
  simp only [timeWeight, sub_zero]
  rw [integral_mul_const, mul_comm]

/-- A weak balance `u_t = div J + S`, `u(0) = u₀`, gives `∫∫ u = T ∫ u₀ + ∫∫ S (T - t)`: this is the
integral over `(0, T)` of the balance of the total mass of `u`. -/
theorem mean_of_weakBalance {Ω : Set Space} {T : ℝ} {u S : ℝ × Space → ℝ}
    {J : Fin 3 → ℝ × Space → ℝ} {u₀ : Space → ℝ} (hu : WeakBalance Ω T u J S u₀) :
    (∫ z, u z ∂cylinderMeasure Ω T) =
      T * (∫ x, u₀ x ∂spatialMeasure Ω) + ∫ z, S z * (T - z.1) ∂cylinderMeasure Ω T := by
  obtain ⟨h1, -, h3, -, h5⟩ := hu _ (isTerminalTest_timeWeight Ω T)
  simp only [timeWeight_derivs, mul_neg, mul_one, neg_neg, add_zero] at h1 h5
  rw [integral_sub (by simpa using h1.neg) h3, integral_mul_timeWeight] at h5
  exact sub_eq_iff_eq_add.1 h5

section Corollaries

variable {Ω : Set Space} {T P A B C σB lam q : ℝ} {β h : ℝ → ℝ} {φ₀ : H1 Ω} {θ₀ : Space → ℝ}
  {σ₀ : SpatialL2 Ω} {φ μ θ σ : SobolevField Ω T}
  (hs : IsWeakEntropySolution Ω T P A B C σB lam q β h φ₀ θ₀ σ₀ φ μ θ σ)

include hs

/-- Mass balance of the tumour phase, integrated over `(0, T)`: `φ` changes its total mass only by
the source `(P σ - A) h(φ)`. -/
theorem phase_mass_balance :
    (∫ z, φ.value z ∂cylinderMeasure Ω T) = T * (∫ x, valueMap Ω φ₀ x ∂spatialMeasure Ω) +
      ∫ z, (P * σ.value z - A) * h (φ.value z) * (T - z.1) ∂cylinderMeasure Ω T :=
  mean_of_weakBalance hs.phase_equation

/-- Mass balance of the nutrient, integrated over `(0, T)`: `σ` changes its total mass only by the
consumption `C σ h(φ)` and the supply `B (σ_B - σ)`. -/
theorem nutrient_mass_balance :
    (∫ z, σ.value z ∂cylinderMeasure Ω T) = T * (∫ x, σ₀ x ∂spatialMeasure Ω) +
      ∫ z, (-C * σ.value z * h (φ.value z) + B * (σB - σ.value z)) * (T - z.1)
        ∂cylinderMeasure Ω T :=
  mean_of_weakBalance hs.nutrient_equation

/-- The entropy production of a weak entropy solution is nonnegative almost everywhere. -/
theorem entropyProduction_nonneg :
    ∀ᵐ z ∂cylinderMeasure Ω T, 0 ≤ entropyProduction Ω T q μ θ z := by
  filter_upwards [hs.temperature_positive] with z hz
  have h1 : 0 ≤ Real.rpow (θ.value z) q := Real.rpow_nonneg hz.le q
  unfold entropyProduction conductivity
  positivity

/-- The entropy inequality for the test function `T - t`: the space-time integral of the entropy
`log θ + φ` is at least `T` times the initial entropy plus the entropy production with weight
`T - t`. -/
theorem entropy_balance_le :
    T * (∫ x, Real.log (θ₀ x) + valueMap Ω φ₀ x ∂spatialMeasure Ω) +
        ∫ z, entropyProduction Ω T q μ θ z * (T - z.1) ∂cylinderMeasure Ω T ≤
      ∫ z, Real.log (θ.value z) + φ.value z ∂cylinderMeasure Ω T := by
  obtain ⟨h0, -, -, h1⟩ := hs.entropy_inequality
  obtain ⟨-, -, h4, -, h5⟩ := h1 _ (isTerminalTest_timeWeight Ω T)
    fun z hz => sub_nonneg.2 hz.1.2
  simp only [timeWeight_derivs, mul_neg, mul_one, neg_neg, add_zero] at h5
  rw [integral_sub h0 h4, integral_mul_timeWeight] at h5
  exact le_sub_iff_add_le.1 h5

/-- The entropy production of a weak entropy solution with weight `T - t` is nonnegative. -/
theorem integral_entropyProduction_nonneg :
    0 ≤ ∫ z, entropyProduction Ω T q μ θ z * (T - z.1) ∂cylinderMeasure Ω T := by
  have h1 : ∀ᵐ z ∂cylinderMeasure Ω T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  refine integral_nonneg_of_ae ?_
  filter_upwards [h1, entropyProduction_nonneg hs] with z hz hD
  exact mul_nonneg hD (sub_nonneg.2 hz.2.le)

/-- Second law: the mean over `(0, T)` of the total entropy `∫ log θ + φ` of a weak entropy solution
is at least the initial entropy; both sides are multiplied by `T`. -/
theorem initial_entropy_le :
    T * (∫ x, Real.log (θ₀ x) + valueMap Ω φ₀ x ∂spatialMeasure Ω) ≤
      ∫ z, Real.log (θ.value z) + φ.value z ∂cylinderMeasure Ω T :=
  (le_add_of_nonneg_right (integral_entropyProduction_nonneg hs)).trans (entropy_balance_le hs)

end Corollaries

/-- The balances for the solution of `exists_solution_ball`, where `φ₀` and `σ₀` have the masses `0`
and `1/2` and the initial entropy is `0`: the space-time integral of the entropy `log θ + φ` is at
least the entropy production with weight `T - t`, which is nonnegative. -/
theorem exists_solution_ball_balances {T : ℝ} (hT : 0 < T) :
    ∃ φ μ θ σ : SobolevField ballOne T,
      IsWeakEntropySolution ballOne T 2 1 1 1 (1 / 2) 2 (5 / 2) (fun r => r ^ 3 + r) ramp
        initialPhase (fun x => Real.exp (x 0)) initialNutrient φ μ θ σ ∧
      (∫ z, φ.value z ∂cylinderMeasure ballOne T) =
        ∫ z, (2 * σ.value z - 1) * ramp (φ.value z) * (T - z.1) ∂cylinderMeasure ballOne T ∧
      (∫ z, σ.value z ∂cylinderMeasure ballOne T) = T / 2 +
        ∫ z, (1 / 2 - σ.value z - σ.value z * ramp (φ.value z)) * (T - z.1)
          ∂cylinderMeasure ballOne T ∧
      0 ≤ ∫ z, entropyProduction ballOne T (5 / 2) μ θ z * (T - z.1)
        ∂cylinderMeasure ballOne T ∧
      (∫ z, entropyProduction ballOne T (5 / 2) μ θ z * (T - z.1)
        ∂cylinderMeasure ballOne T) ≤
          ∫ z, Real.log (θ.value z) + φ.value z ∂cylinderMeasure ballOne T := by
  obtain ⟨φ, μ, θ, σ, hs⟩ := exists_solution_ball hT
  refine ⟨φ, μ, θ, σ, hs, ?_, ?_, integral_entropyProduction_nonneg hs, ?_⟩
  · rw [phase_mass_balance hs, integral_initialPhase, mul_zero, zero_add]
  · rw [nutrient_mass_balance hs, integral_initialNutrient, mul_one_div]
    congr with z
    ring
  · have h1 : (∫ x, Real.log (Real.exp (x 0)) + valueMap ballOne initialPhase x ∂ν) = 0 := by
      simp only [Real.log_exp]
      rw [integral_add (memLp_coord.integrable one_le_two)
        ((Lp.memLp _).integrable one_le_two), integral_coord, integral_initialPhase, add_zero]
    simpa only [h1, mul_zero, zero_add] using entropy_balance_le hs

end DomainsTest.Biology.WeakEntropyTumor

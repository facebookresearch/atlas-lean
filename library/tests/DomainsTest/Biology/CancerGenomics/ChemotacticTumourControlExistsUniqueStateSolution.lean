/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticTumourControlExistsUniqueStateSolution
import DomainsTest.Biology.CancerGenomics.ChemotacticTumourControl
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Tests for the strong well-posedness of the chemotactic tumour system

`exists_unique_stateSolution` is applied to two models on the unit ball.

* A model with the singular double-well potential `r² / (1 - r²) - 2 r²` on `(r₋, r₊) = (-1, 1)`,
  proliferation `P ≡ 1`, distinct relaxation constants and initial data `(-4/9, 1/2, 2/9)`. For the
  nonzero control `(7/6, 7/6)` these constants are a steady state, so every strong solution equals
  them almost everywhere on `Q`, and the uniform bounds are compared with them. A control that
  oscillates in time has a strong solution too, and one `δ > 0` keeps `φ` in `[-1 + δ, 1 - δ]` for
  all controls below `2`.
* The model `witness` of `DomainsTest.Biology.CancerGenomics.ChemotacticTumourControl`, with
  `(r₋, r₊) = ℝ`: every strong solution for the zero control vanishes almost everywhere on `Q`,
  and the strong solutions for controls below `R` have one common bound.

For every model satisfying `Model.Assumptions` and every bounded control, uniqueness and the
continuity of `φ` show that two strong solutions for the same control have the same tumour
fraction `φ` at every point of `Q̄`, so at the final time as well.
-/

open MeasureTheory Set
open scoped ContDiff
open Domains.Biology.CancerGenomics.ChemotacticTumourControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (MemH1On)
open DomainsTest.Biology.CancerGenomics.ChemotacticTumourControl
open WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted

namespace DomainsTest.Biology.CancerGenomics.ChemotacticTumourControlExistsUniqueStateSolution

private theorem finite_Q {M : Model} (hM : IsSmoothBoundedDomain M.Ω) :
    IsFiniteMeasure (volume.restrict M.Q) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_cylinder_lt_top hM.isBounded M.T⟩

/-! ### Constant functions -/

/-- The integral of a directional derivative of a test function vanishes. -/
private theorem integral_fderiv_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (m : Measure V)
    [m.IsAddHaarMeasure] {ψ : V → ℝ} (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : V) :
    ∫ z, fderiv ℝ ψ z v ∂m = 0 := by
  have h1 : Continuous fun z => fderiv ℝ ψ z v :=
    (h.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : HasCompactSupport fun z => fderiv ℝ ψ z v :=
    hc.fderiv_apply ℝ v
  have h3 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := m)
    (f := fun _ : V => (1 : ℝ)) (g := ψ) (v := v) (by simp)
    (by simpa using h1.integrable_of_hasCompactSupport h2)
    (by simpa using h.continuous.integrable_of_hasCompactSupport hc)
    (by fun_prop) fun z _ => h.differentiable (by simp) z
  simpa using h3

private theorem setIntegral_fderiv_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (m : Measure V)
    [m.IsAddHaarMeasure] {ψ : V → ℝ} (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) {S : Set V}
    (hS : tsupport ψ ⊆ S) (c : ℝ) (v : V) : ∫ z in S, c * fderiv ℝ ψ z v ∂m = 0 := by
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_,
    integral_fderiv_eq_zero m h hc, mul_zero]
  rw [fderiv_of_notMem_tsupport ℝ fun h => hz (hS h)]
  rfl

private theorem finite_dom {Ω : Set Space} (hΩ : IsSmoothBoundedDomain Ω) :
    IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩

private theorem finite_cyl {Ω : Set Space} (hΩ : IsSmoothBoundedDomain Ω) (T : ℝ) :
    IsFiniteMeasure (volume.restrict (cylinder Ω T)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_cylinder_lt_top hΩ.isBounded T⟩

private theorem memH1On_const {Ω : Set Space} (c : ℝ) (hΩ : IsSmoothBoundedDomain Ω) :
    MemH1On Ω fun _ => c := by
  have := finite_dom hΩ
  refine ⟨memLp_const c, fun i => ⟨0, MemLp.zero, fun ψ hψ => ?_⟩⟩
  simpa [partialDeriv] using setIntegral_fderiv_eq_zero volume hψ.1 hψ.2.1 hψ.2.2 c _

private theorem memNeumannH2_const {Ω : Set Space} (c : ℝ) (hΩ : IsSmoothBoundedDomain Ω) :
    MemNeumannH2 Ω fun _ => c := by
  have := finite_dom hΩ
  refine ⟨memLp_const c, fun _ => 0, 0, fun i => ⟨MemLp.zero, fun ψ hψ => ?_⟩, MemLp.zero,
    fun v _ => by simp⟩
  simpa [partialDeriv] using setIntegral_fderiv_eq_zero volume hψ.1 hψ.2.1 hψ.2.2 c _

private theorem hasNeumannLaplacian_const {Ω : Set Space} (c T : ℝ)
    (hΩ : IsSmoothBoundedDomain Ω) :
    HasNeumannLaplacian Ω T (fun _ => c) (fun _ => 0) 0 := by
  have := finite_cyl hΩ T
  have : (volume : Measure SpaceTime).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  refine ⟨⟨memLp_const c, fun _ => MemLp.zero, fun ψ hψ i => ?_⟩, MemLp.zero, fun v _ => by simp⟩
  simpa using setIntegral_fderiv_eq_zero (volume : Measure SpaceTime) hψ.1 hψ.2.1 hψ.2.2 c _

private theorem hasWeakTimeDerivInitial_const {Ω : Set Space} (c : ℝ) {T : ℝ} (hT : 0 < T)
    (hΩ : IsSmoothBoundedDomain Ω) :
    HasWeakTimeDerivInitial Ω T (fun _ => c) 0 fun _ => c := by
  have := finite_dom hΩ
  have := finite_cyl hΩ T
  refine ⟨memLp_const c, MemLp.zero, memLp_const c, fun ψ hψ => ?_⟩
  have h1 : Continuous fun z : SpaceTime => fderiv ℝ ψ z (0, 1) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : Integrable fun z : SpaceTime => fderiv ℝ ψ z (0, 1) :=
    h1.integrable_of_hasCompactSupport (hψ.2.1.fderiv_apply ℝ _)
  have h3 : ∀ x : Space, ∫ t in Ioo 0 T, fderiv ℝ ψ (x, t) (0, 1) = -ψ (x, 0) := fun x => by
    have hd : ∀ t ∈ uIcc 0 T, HasDerivAt (fun t => ψ (x, t)) (fderiv ℝ ψ (x, t) (0, 1)) t := by
      intro t _
      have h4 := (hψ.1.differentiable (by simp) (x, t)).hasFDerivAt
      exact h4.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    have h5 : ψ (x, T) = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl T (hψ.2.2 h).2
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((h1.comp (by fun_prop : Continuous fun t : ℝ => (x, t))).intervalIntegrable _ _), h5,
      zero_sub]
  have h6 : ∫ z in cylinder Ω T, fderiv ℝ ψ z (0, 1) = -∫ x in Ω, ψ (x, 0) := by
    rw [cylinder, Measure.volume_eq_prod, setIntegral_prod _ h2.integrableOn, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ h3)
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero]
  rw [integral_const_mul, h6, integral_const_mul, mul_neg]

/-! ### A singular double-well potential -/

/-- The unit ball with `F₁(r) = r² / (1 - r²)` on `(-1, 1)`, `F₁ = +∞` outside, `F₂(r) = -2 r²`,
`β = 2`, `P ≡ 𝕙 ≡ 1` and the constant initial data `(-4/9, 1/2, 2/9)`. -/
private noncomputable def singular : Model where
  Ω := Metric.ball 0 1
  T := 1
  α := 1
  β := 2
  χ := 1
  P := fun _ => 1
  h := fun _ => 1
  F₁ := fun r => (ENNReal.ofReal (1 - r ^ 2))⁻¹ - 1
  F₂ := fun r => -2 * r ^ 2
  rMinus := ((-1 : ℝ) : EReal)
  rPlus := ((1 : ℝ) : EReal)
  μ₀ := fun _ => -4 / 9
  φ₀ := fun _ => 1 / 2
  σ₀ := fun _ => 2 / 9

private theorem singular_interval : singular.interval = Ioo (-1) 1 := by
  ext r
  simp only [Model.interval, singular, mem_ofPred_eq, mem_Ioo, EReal.coe_lt_coe_iff]

private theorem one_sub_sq_pos {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - r ^ 2 := by
  nlinarith [hr.1, hr.2]

private theorem singular_F₁ {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    singular.F₁ r = ENNReal.ofReal ((1 - r ^ 2)⁻¹ - 1) := by
  have h := one_sub_sq_pos hr
  simp only [singular]
  rw [← ENNReal.ofReal_inv_of_pos h, ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]

private theorem singular_toReal {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    (singular.F₁ r).toReal = (1 - r ^ 2)⁻¹ - 1 := by
  have h := one_sub_sq_pos hr
  rw [singular_F₁ hr, ENNReal.toReal_ofReal]
  rw [sub_nonneg, one_le_inv₀ h]
  linarith [sq_nonneg r]

private theorem singular_top {r : ℝ} (hr : r ∉ Ioo (-1 : ℝ) 1) : singular.F₁ r = ⊤ := by
  have h : 1 - r ^ 2 ≤ 0 := by
    by_contra hcon
    push Not at hcon
    exact hr ⟨by nlinarith, by nlinarith⟩
  simp [singular, ENNReal.ofReal_eq_zero.2 h]

private theorem hasDerivAt_sq (r : ℝ) : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
  simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 r

private theorem singular_deriv_F {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    deriv singular.F r = 2 * r / (1 - r ^ 2) ^ 2 - 4 * r := by
  have h := one_sub_sq_pos hr
  have h1 : singular.F =ᶠ[nhds r] fun r => ((1 - r ^ 2)⁻¹ - 1) + -2 * r ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    rw [Model.F, singular_toReal hs]
    rfl
  have h2 : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * r)) r :=
    HasDerivAt.const_sub 1 (hasDerivAt_sq r)
  have h3 : HasDerivAt (fun r : ℝ => (1 - r ^ 2)⁻¹ - 1) (-(-(2 * r)) / (1 - r ^ 2) ^ 2) r :=
    HasDerivAt.sub_const 1 (HasDerivAt.fun_inv h2 h.ne')
  rw [h1.deriv_eq]
  refine (HasDerivAt.fun_add h3 (HasDerivAt.const_mul (-2 : ℝ) (hasDerivAt_sq r))).deriv.trans ?_
  ring

/-- Lower bound of the derivative near the right endpoint. -/
private theorem singular_deriv_large (C : ℝ) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1)
    (h : 1 - 1 / (2 * (|C| + 5)) ≤ r) : C ≤ deriv singular.F r := by
  have hC := abs_nonneg C
  have h0 : 1 / (2 * (|C| + 5)) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1 := one_sub_sq_pos hr
  have h2 : 1 - r ^ 2 ≤ 1 / (|C| + 5) := by
    have h3 : 1 / (|C| + 5) = 2 * (1 / (2 * (|C| + 5))) := by field_simp
    rw [h3]
    nlinarith [hr.2]
  have h4 : |C| + 5 ≤ (1 - r ^ 2)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) h1, ← one_div]
    exact h2
  have h5 : (1 - r ^ 2)⁻¹ ≤ 2 * r / (1 - r ^ 2) ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ h1 (by positivity)]
    nlinarith [sq_nonneg r]
  rw [singular_deriv_F hr]
  linarith [le_abs_self C, hr.2]

private theorem singular_deriv_neg {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    deriv singular.F (-r) = -deriv singular.F r := by
  rw [singular_deriv_F hr, singular_deriv_F ⟨by linarith [hr.2], by linarith [hr.1]⟩]
  ring

private theorem endpoint_mem (C : ℝ) : 1 - 1 / (2 * (|C| + 5)) ∈ Ioo (-1 : ℝ) 1 := by
  have h0 : 1 / (2 * (|C| + 5)) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [abs_nonneg C]
  have h1 : 0 < 1 / (2 * (|C| + 5)) := by positivity
  constructor <;> linarith

private theorem singular_convex (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    singular.F₁ (a * x + b * y) ≤
      ENNReal.ofReal a * singular.F₁ x + ENNReal.ofReal b * singular.F₁ y := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    simp [hab]
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero] at hab
    simp [hab]
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  swap
  · rw [singular_top hx, ENNReal.mul_top (ENNReal.ofReal_pos.2 ha).ne', top_add]
    exact le_top
  by_cases hy : y ∈ Ioo (-1 : ℝ) 1
  swap
  · rw [singular_top hy, ENNReal.mul_top (ENNReal.ofReal_pos.2 hb).ne', add_top]
    exact le_top
  have hz : a * x + b * y ∈ Ioo (-1 : ℝ) 1 := by
    have := convex_Ioo (-1 : ℝ) 1 hx hy ha.le hb.le hab
    simpa using this
  have hs := one_sub_sq_pos hx
  have ht := one_sub_sq_pos hy
  have hs' : 0 ≤ (1 - x ^ 2)⁻¹ - 1 := by
    rw [sub_nonneg, one_le_inv₀ hs]; linarith [sq_nonneg x]
  have ht' : 0 ≤ (1 - y ^ 2)⁻¹ - 1 := by
    rw [sub_nonneg, one_le_inv₀ ht]; linarith [sq_nonneg y]
  rw [singular_F₁ hx, singular_F₁ hy, singular_F₁ hz, ← ENNReal.ofReal_mul ha.le,
    ← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  obtain rfl : b = 1 - a := by linarith
  have h1 : 0 < a * (1 - x ^ 2) + (1 - a) * (1 - y ^ 2) := by positivity
  have h2 : a * (1 - x ^ 2) + (1 - a) * (1 - y ^ 2) ≤ 1 - (a * x + (1 - a) * y) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (x - y))]
  have h3 : (1 - (a * x + (1 - a) * y) ^ 2)⁻¹ ≤ (a * (1 - x ^ 2) + (1 - a) * (1 - y ^ 2))⁻¹ :=
    inv_anti₀ h1 h2
  have h4 : (a * (1 - x ^ 2) + (1 - a) * (1 - y ^ 2))⁻¹ ≤
      a * (1 - x ^ 2)⁻¹ + (1 - a) * (1 - y ^ 2)⁻¹ := by
    generalize 1 - x ^ 2 = s at *
    generalize 1 - y ^ 2 = t at *
    rw [inv_le_iff_one_le_mul₀ h1]
    have h5 : (a * s⁻¹ + (1 - a) * t⁻¹) * (a * s + (1 - a) * t) - 1 =
        a * (1 - a) * (s - t) ^ 2 * (s⁻¹ * t⁻¹) := by
      field_simp
      ring
    have h6 : 0 ≤ a * (1 - a) * (s - t) ^ 2 * (s⁻¹ * t⁻¹) := by positivity
    linarith
  linarith

private theorem singular_assumptions : singular.Assumptions where
  domain := isSmoothBoundedDomain_ball
  T_pos := one_pos
  α_pos := one_pos
  β_pos := two_pos
  χ_pos := one_pos
  F₁_convex := singular_convex
  F₁_lsc := by
    refine Continuous.lowerSemicontinuous ?_
    exact (ENNReal.continuous_sub_right 1).comp
      ((ENNReal.continuous_ofReal.comp (by fun_prop)).inv)
  F₁_zero := by simp [singular]
  F₂_contDiff := by simp only [singular]; fun_prop
  F₂_deriv_lipschitz := by
    have h : deriv singular.F₂ = fun r => -4 * r := by
      funext r
      refine (HasDerivAt.const_mul (-2 : ℝ) (hasDerivAt_sq r)).deriv.trans ?_
      ring
    rw [h]
    refine ⟨4, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    norm_num
  rMinus_neg := by
    simp only [singular]
    exact_mod_cast (by norm_num : (-1 : ℝ) < 0)
  rPlus_pos := by
    simp only [singular]
    exact_mod_cast one_pos (α := ℝ)
  F₁_ne_top := fun r hr => by
    rw [singular_interval] at hr
    rw [singular_F₁ hr]
    exact ENNReal.ofReal_ne_top
  F₁_contDiffOn := by
    rw [singular_interval]
    have h : ContDiffOn ℝ 5 (fun r : ℝ => (1 - r ^ 2)⁻¹ - 1) (Ioo (-1) 1) :=
      ((by fun_prop : ContDiffOn ℝ 5 (fun r : ℝ => 1 - r ^ 2) (Ioo (-1) 1)).inv
        fun r hr => (one_sub_sq_pos hr).ne').sub contDiffOn_const
    exact h.congr fun r hr => singular_toReal hr
  deriv_F_upper := fun C => by
    rw [singular_interval]
    exact ⟨_, endpoint_mem C, fun r hr h => singular_deriv_large C hr h⟩
  deriv_F_lower := fun C => by
    rw [singular_interval]
    have h := endpoint_mem (-C)
    refine ⟨-(1 - 1 / (2 * (|-C| + 5))), ⟨by linarith [h.2], by linarith [h.1]⟩, fun r hr hle => ?_⟩
    have hr' : -r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h1 := singular_deriv_large (-C) hr' (by linarith)
    rw [singular_deriv_neg hr] at h1
    linarith
  P_nonneg := fun _ => zero_le_one
  P_contDiff := contDiff_const
  P_bounded := fun k _ => ⟨1, fun r => by
    simp only [singular, iteratedDeriv_const]; split_ifs <;> simp⟩
  P_lipschitz := ⟨0, LipschitzWith.const 1⟩
  h_nonneg := fun _ => zero_le_one
  h_contDiff := contDiff_const
  h_bounded := fun k _ => ⟨1, fun r => by
    simp only [singular, iteratedDeriv_const]; split_ifs <;> simp⟩
  h_lipschitz := ⟨0, LipschitzWith.const 1⟩
  h_pos := fun _ _ => one_pos
  μ₀_memH1 := memH1On_const _ isSmoothBoundedDomain_ball
  μ₀_bdd := memLp_top_const _
  σ₀_memH1 := memH1On_const _ isSmoothBoundedDomain_ball
  σ₀_bdd := memLp_top_const _
  φ₀_memW0 := memNeumannH2_const _ isSmoothBoundedDomain_ball
  φ₀_continuousOn := continuousOn_const
  φ₀_mem := fun _ _ => by
    rw [singular_interval]
    simp only [singular]
    constructor <;> norm_num

private theorem singular_volume_Q_pos : 0 < volume singular.Q := by
  have h : IsOpen singular.Q := Metric.isOpen_ball.prod isOpen_Ioo
  exact h.measure_pos volume ⟨(0, 1 / 2), by simp [singular], by simp [singular]; norm_num⟩

/-- The constants `(-4/9, 1/2, 2/9)` are a strong solution for the control `(7/6, 7/6)`. -/
private theorem singular_steady : singular.IsStateSolution (fun _ => 7 / 6, fun _ => 7 / 6)
    (fun _ => -4 / 9) (fun _ => 1 / 2) (fun _ => 2 / 9) := by
  have hΩ := singular_assumptions.domain
  have := finite_Q hΩ
  refine ⟨⟨0, 0, 0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0,
    hasWeakTimeDerivInitial_const _ one_pos hΩ, hasWeakTimeDerivInitial_const _ one_pos hΩ,
    hasWeakTimeDerivInitial_const _ one_pos hΩ, hasNeumannLaplacian_const _ _ hΩ,
    hasNeumannLaplacian_const _ _ hΩ, hasNeumannLaplacian_const _ _ hΩ, ae_of_all _ fun z => ?_⟩,
    memLp_top_const _, memLp_top_const _, continuousOn_const, fun _ _ => ?_⟩
  · have hF := singular_deriv_F (r := 1 / 2) (by constructor <;> norm_num)
    simp only [hF, Model.coupling]
    simp only [singular]
    norm_num
  · rw [singular_interval]
    constructor <;> norm_num

/-- The control `(7/6, 7/6)` lies in the ball `U₂`. -/
private theorem singular_steady_mem :
    ((fun _ => 7 / 6, fun _ => 7 / 6) : Control) ∈ singular.controlBall 2 := by
  have h : eLpNorm (fun _ : SpaceTime => (7 / 6 : ℝ)) ⊤ (volume.restrict singular.Q) <
      ENNReal.ofReal 2 := by
    refine (eLpNorm_le_of_ae_bound (C := 7 / 6) aestronglyMeasurable_const
      (ae_of_all _ fun _ => by norm_num)).trans_lt ?_
    simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul]
    exact (ENNReal.ofReal_lt_ofReal_iff two_pos).2 (by norm_num)
  exact ⟨memLp_top_const _, memLp_top_const _, max_lt h h⟩

/-- **Uniqueness at a nonzero steady state.** Every strong solution for the control `(7/6, 7/6)` is
the constant `(-4/9, 1/2, 2/9)` almost everywhere, and the uniform constants of the theorem enclose
it strictly inside `(-1, 1)`. -/
example : ∃ rLow rHigh K : ℝ, -1 < rLow ∧ rLow ≤ 1 / 2 ∧ 1 / 2 ≤ rHigh ∧ rHigh < 1 ∧ 4 / 9 ≤ K ∧
    ∀ μ φ σ : SpaceTime → ℝ,
      singular.IsStateSolution (fun _ => 7 / 6, fun _ => 7 / 6) μ φ σ →
        (∀ᵐ z ∂(volume.restrict singular.Q), μ z = -4 / 9 ∧ φ z = 1 / 2 ∧ σ z = 2 / 9) ∧
          (∀ z ∈ closure singular.Q, rLow ≤ φ z ∧ φ z ≤ rHigh) := by
  obtain ⟨a, b, K, ha, hb, h⟩ := exists_unique_stateSolution singular singular_assumptions 2
  obtain ⟨-, huniq, hbd⟩ := h _ singular_steady_mem
  obtain ⟨h1, h2, -⟩ := hbd _ _ _ singular_steady
  have hne : volume.restrict singular.Q ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; exact singular_volume_Q_pos.ne'
  have h0 : ((0, 1 / 2) : SpaceTime) ∈ closure singular.Q :=
    subset_closure ⟨by simp [singular], by simp [singular]; norm_num⟩
  rw [singular_interval] at ha hb
  refine ⟨a, b, K, ha.1, (h1 _ h0).1, (h1 _ h0).2, hb.2, ?_, fun μ φ σ hst => ⟨?_, ?_⟩⟩
  · rw [eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const _ hne] at h2
    have h3 : ENNReal.ofReal (4 / 9) ≤ ENNReal.ofReal K := by
      refine le_trans (le_of_eq ?_) h2
      rw [← ofReal_norm]
      norm_num
    exact (ENNReal.ofReal_le_ofReal_iff' .. |>.1 h3).resolve_right (by norm_num)
  · obtain ⟨e1, e2, e3⟩ := huniq _ _ _ _ _ _ hst singular_steady
    filter_upwards [e1, e2, e3] with z z1 z2 z3 using ⟨z1, z2, z3⟩
  · exact (hbd _ _ _ hst).1

/-- **Uniform separation from the pure phases.** One `δ > 0` keeps the tumour fraction of every
strong solution in `[-1 + δ, 1 - δ]`, for all controls below `2`. -/
private theorem singular_separation : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ singular.controlBall 2,
    ∀ μ φ σ : SpaceTime → ℝ, singular.IsStateSolution u μ φ σ →
      ∀ z ∈ closure singular.Q, |φ z| ≤ 1 - δ := by
  obtain ⟨a, b, K, ha, hb, h⟩ := exists_unique_stateSolution singular singular_assumptions 2
  rw [singular_interval] at ha hb
  refine ⟨min (a + 1) (1 - b), lt_min (by linarith [ha.1]) (by linarith [hb.2]),
    fun u hu μ φ σ hst z hz => ?_⟩
  obtain ⟨h1, h2⟩ := ((h u hu).2.2 μ φ σ hst).1 z hz
  have h3 := min_le_left (a + 1) (1 - b)
  have h4 := min_le_right (a + 1) (1 - b)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Existence for a control that changes sign.** The oscillating control
`(cos (10 t), -cos (10 t))` has a strong solution, and its tumour fraction stays away from the pure
phases `-1` and `1`. -/
example : ∃ μ φ σ : SpaceTime → ℝ,
    singular.IsStateSolution (fun z => Real.cos (10 * z.2), fun z => -Real.cos (10 * z.2)) μ φ σ ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ closure singular.Q, |φ z| ≤ 1 - δ := by
  have hc : Continuous fun z : SpaceTime => Real.cos (10 * z.2) := by fun_prop
  have hb : ∀ {f : SpaceTime → ℝ}, Continuous f → (∀ z, |f z| ≤ 1) →
      MemLp f ⊤ (volume.restrict singular.Q) ∧
        eLpNorm f ⊤ (volume.restrict singular.Q) < ENNReal.ofReal 2 := by
    intro f hf h1
    refine ⟨memLp_top_of_bound hf.aestronglyMeasurable 1 (ae_of_all _ h1), ?_⟩
    refine (eLpNorm_le_of_ae_bound (C := 1) hf.aestronglyMeasurable (ae_of_all _ h1)).trans_lt ?_
    simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul]
    exact (ENNReal.ofReal_lt_ofReal_iff two_pos).2 one_lt_two
  obtain ⟨m1, n1⟩ := hb hc fun z => Real.abs_cos_le_one _
  obtain ⟨m2, n2⟩ := hb hc.neg fun z => by
    rw [Pi.neg_apply, abs_neg]; exact Real.abs_cos_le_one _
  have hu : ((fun z => Real.cos (10 * z.2), fun z => -Real.cos (10 * z.2)) : Control) ∈
      singular.controlBall 2 := ⟨m1, m2, max_lt n1 n2⟩
  obtain ⟨_, _, _, _, _, h⟩ := exists_unique_stateSolution singular singular_assumptions 2
  obtain ⟨μ, φ, σ, hst⟩ := (h _ hu).1
  obtain ⟨δ, hδ, hsep⟩ := singular_separation
  exact ⟨μ, φ, σ, hst, δ, hδ, hsep _ hu μ φ σ hst⟩

/-! ### A regular potential -/

/-- For `witness`, whose potential is finite on `ℝ`, every strong solution for the zero control
vanishes almost everywhere. -/
example (μ φ σ : SpaceTime → ℝ) (h : witness.IsStateSolution 0 μ φ σ) :
    μ =ᵐ[volume.restrict witness.Q] 0 ∧ φ =ᵐ[volume.restrict witness.Q] 0 ∧
      σ =ᵐ[volume.restrict witness.Q] 0 := by
  obtain ⟨_, _, _, _, _, hw⟩ := exists_unique_stateSolution witness witness_assumptions 1
  refine (hw 0 ⟨MemLp.zero, MemLp.zero, ?_⟩).2.1 _ _ _ _ _ _ h witness_isStateSolution
  simp [Model.supNorm]

/-- For `witness`, one constant bounds every component of every strong solution for all controls
below `R`, although the interval `(r₋, r₊) = ℝ` gives no bound of `φ`. -/
example (R : ℝ) : ∃ C : ℝ, ∀ u ∈ witness.controlBall R, ∀ μ φ σ : SpaceTime → ℝ,
    witness.IsStateSolution u μ φ σ →
      ∀ᵐ z ∂(volume.restrict witness.Q), |μ z| ≤ C ∧ |φ z| ≤ C ∧ |σ z| ≤ C := by
  obtain ⟨a, b, K, -, -, h⟩ := exists_unique_stateSolution witness witness_assumptions R
  refine ⟨max K 0 + (|a| + |b|), fun u hu μ φ σ hst => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (h u hu).2.2 μ φ σ hst
  have key : ∀ {f : SpaceTime → ℝ}, MemLp f ⊤ (volume.restrict witness.Q) →
      eLpNorm f ⊤ (volume.restrict witness.Q) ≤ ENNReal.ofReal K →
      ∀ᵐ z ∂(volume.restrict witness.Q), |f z| ≤ max K 0 := by
    intro f hf hK
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at hK
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict witness.Q)] with z hz
    have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hz.trans hK)
    rw [ENNReal.toReal_ofReal'] at h4
    simpa using h4
  have hQ : MeasurableSet witness.Q := (Metric.isOpen_ball.prod isOpen_Ioo).measurableSet
  filter_upwards [key hst.2.1 h2, key hst.2.2.1 h3, ae_restrict_mem hQ] with z z1 z2 hz
  obtain ⟨h4, h5⟩ := h1 z (subset_closure hz)
  have pa := abs_nonneg a
  have pb := abs_nonneg b
  have pK := le_max_right K 0
  refine ⟨by linarith, abs_le.2 ⟨?_, ?_⟩, by linarith⟩
  · linarith [neg_abs_le a]
  · linarith [le_abs_self b]

/-! ### A corollary for every model -/

/-- Two strong solutions for the same bounded control have the same tumour fraction at every point
of `Q̄`. -/
private theorem phase_eq (M : Model) (hM : M.Assumptions) (hQ : IsOpen M.Q) {u : Control}
    (h₁ : MemLp u.1 ⊤ (volume.restrict M.Q)) (h₂ : MemLp u.2 ⊤ (volume.restrict M.Q))
    {μ φ σ μ' φ' σ' : SpaceTime → ℝ} (h : M.IsStateSolution u μ φ σ)
    (h' : M.IsStateSolution u μ' φ' σ') : EqOn φ φ' (closure M.Q) := by
  have hfin : M.supNorm u < ⊤ := max_lt h₁.eLpNorm_lt_top h₂.eLpNorm_lt_top
  obtain ⟨_, _, _, _, _, hw⟩ :=
    exists_unique_stateSolution M hM ((M.supNorm u).toReal + 1)
  have hu : u ∈ M.controlBall ((M.supNorm u).toReal + 1) := by
    refine ⟨h₁, h₂, (ENNReal.lt_ofReal_iff_toReal_lt hfin.ne).2 (by linarith)⟩
  have h1 := ((hw u hu).2.1 _ _ _ _ _ _ h h').2.1
  have c1 := h.2.2.2.1
  have c2 := h'.2.2.2.1
  exact (Measure.eqOn_open_of_ae_eq h1 hQ (c1.mono subset_closure)
    (c2.mono subset_closure)).of_subset_closure c1 c2 subset_closure subset_rfl

/-- The tumour fraction at the final time, which enters the terminal cost, does not depend on the
choice of the strong solution. -/
example {u : Control} (h₁ : MemLp u.1 ⊤ (volume.restrict singular.Q))
    (h₂ : MemLp u.2 ⊤ (volume.restrict singular.Q)) {μ φ σ μ' φ' σ' : SpaceTime → ℝ}
    (h : singular.IsStateSolution u μ φ σ) (h' : singular.IsStateSolution u μ' φ' σ')
    {x : Space} (hx : x ∈ singular.Ω) : φ (x, singular.T) = φ' (x, singular.T) := by
  refine phase_eq singular singular_assumptions (Metric.isOpen_ball.prod isOpen_Ioo) h₁ h₂ h h' ?_
  rw [Model.Q, cylinder, closure_prod_eq, closure_Ioo (by simp [singular])]
  exact ⟨subset_closure hx, by simp [singular]⟩

end DomainsTest.Biology.CancerGenomics.ChemotacticTumourControlExistsUniqueStateSolution

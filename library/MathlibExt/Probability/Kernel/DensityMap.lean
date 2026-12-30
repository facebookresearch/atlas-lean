/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.CompNotation
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Markov kernels acting on integrable densities

Let `κ` be a Markov kernel from `α` to `β`, and let `μ` and `ν` be measures on `α` and `β` such that
`ν` is σ-finite and `κ ∘ₘ μ` is absolutely continuous with respect to `ν`. Then `κ` maps finite
measures with a density with respect to `μ` to finite measures with a density with respect to `ν`.

## Main definitions

* `ProbabilityTheory.Kernel.densityMap`: the induced linear map from `L¹(μ)` to `L¹(ν)`.

## Main results

* `ProbabilityTheory.Kernel.integral_mul_densityMap`: testing the image density against a bounded
  function is testing the density against the average of this function under the kernel.
* `ProbabilityTheory.Kernel.densityMap_nonneg`, `ProbabilityTheory.Kernel.norm_densityMap_of_nonneg`
  and `ProbabilityTheory.Kernel.norm_densityMap_le`: the map preserves nonnegativity and the norm of
  nonnegative functions, and it is a contraction.
* `ProbabilityTheory.Kernel.comp_withDensity_eq`: for a nonnegative density, the image is the
  density of the image measure.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

namespace MeasureTheory.L1

variable {ν : Measure β}

lemma integrable_mul_of_abs_le (f : Lp ℝ 1 ν) {h : β → ℝ} (hh : Measurable h) {M : ℝ}
    (hM : ∀ y, |h y| ≤ M) : Integrable (fun y => h y * f y) ν :=
  (L1.integrable_coeFn f).bdd_mul hh.aestronglyMeasurable (ae_of_all _ hM)

private lemma abs_indicator_one_le (A : Set β) (y : β) :
    |A.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
  by_cases hy : y ∈ A <;> simp [hy]

private lemma integral_indicator_one_mul {A : Set β} (hA : MeasurableSet A) (g : β → ℝ) :
    ∫ y, A.indicator (fun _ => (1 : ℝ)) y * g y ∂ν = ∫ y in A, g y ∂ν := by
  rw [← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ A <;> simp [hy]

-- Two integrable functions with the same integrals against all measurable functions bounded by one
-- are equal.
lemma ext_of_forall_integral_mul_eq {f g : Lp ℝ 1 ν} (h : ∀ h : β → ℝ, Measurable h →
    (∀ y, |h y| ≤ 1) → ∫ y, h y * f y ∂ν = ∫ y, h y * g y ∂ν) : f = g := by
  refine Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn f)
    (L1.integrable_coeFn g) fun A hA _ => ?_)
  rw [← integral_indicator_one_mul hA, ← integral_indicator_one_mul hA,
    h _ (measurable_const.indicator hA) (abs_indicator_one_le A)]

-- The norm of an integrable function is bounded by its integrals against the measurable functions
-- bounded by one.
lemma norm_le_of_forall_integral_mul_le (g : Lp ℝ 1 ν) {C : ℝ} (hC : ∀ h : β → ℝ, Measurable h →
    (∀ y, |h y| ≤ 1) → ∫ y, h y * g y ∂ν ≤ C) : ‖g‖ ≤ C := by
  have hg : Measurable g := (Lp.stronglyMeasurable g).measurable
  refine le_trans (le_of_eq ?_) (hC (fun y => if 0 ≤ g y then 1 else -1)
    (Measurable.ite (measurableSet_le measurable_const hg) measurable_const measurable_const)
    fun y => by split_ifs <;> simp)
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Real.norm_eq_abs]
  split_ifs with hy
  · rw [abs_of_nonneg hy, one_mul]
  · rw [abs_of_neg (not_le.1 hy), neg_one_mul]

end MeasureTheory.L1

namespace ProbabilityTheory.Kernel

private lemma integral_measure_comp {κ : Kernel α β} {ρ : Measure α} {h : β → ℝ}
    (hh : Integrable h (κ ∘ₘ ρ)) : ∫ y, h y ∂(κ ∘ₘ ρ) = ∫ x, ∫ y, h y ∂κ x ∂ρ := by
  rw [Measure.comp_eq_comp_const_apply] at hh ⊢
  rw [Kernel.integral_comp hh, Kernel.const_apply]

variable (κ : Kernel α β) [IsMarkovKernel κ] {μ : Measure α} {ν : Measure β}

private lemma abs_integral_le_of_abs_le {h : β → ℝ} {M : ℝ} (hM : ∀ y, |h y| ≤ M) (x : α) :
    |∫ y, h y ∂κ x| ≤ M := by
  simpa using norm_integral_le_of_norm_le_const (μ := κ x) (f := h) (C := M) (ae_of_all _ hM)

lemma integrable_integral_mul (f : Lp ℝ 1 μ) {h : β → ℝ} (hh : Measurable h) {M : ℝ}
    (hM : ∀ y, |h y| ≤ M) : Integrable (fun x => (∫ y, h y ∂κ x) * f x) μ :=
  L1.integrable_mul_of_abs_le f (hh.stronglyMeasurable.integral_kernel (κ := κ)).measurable
    (κ.abs_integral_le_of_abs_le hM)

private lemma exists_image_density [SigmaFinite ν] (hκ : κ ∘ₘ μ ≪ ν) (f : Lp ℝ 1 μ) :
    ∃ g : Lp ℝ 1 ν, ∀ (h : β → ℝ) (M : ℝ), Measurable h → (∀ y, |h y| ≤ M) →
      ∫ y, h y * g y ∂ν = ∫ x, (∫ y, h y ∂κ x) * f x ∂μ := by
  -- the positive and negative parts are treated separately
  have key : ∀ f' : α → ℝ, Integrable f' μ → ∃ g : β → ℝ, Integrable g ν ∧
      ∀ (h : β → ℝ) (M : ℝ), Measurable h → (∀ y, |h y| ≤ M) →
        ∫ y, h y * g y ∂ν = ∫ x, (∫ y, h y ∂κ x) * max (f' x) 0 ∂μ := by
    intro f' hf'
    have hfin : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (f' x)) :=
      isFiniteMeasure_withDensity_ofReal hf'.2
    have hac : κ ∘ₘ (μ.withDensity fun x => ENNReal.ofReal (f' x)) ≪ ν :=
      ((withDensity_absolutelyContinuous μ _).comp_right κ).trans hκ
    refine ⟨fun y => ((κ ∘ₘ (μ.withDensity fun x => ENNReal.ofReal (f' x))).rnDeriv ν y).toReal,
      Measure.integrable_toReal_rnDeriv, fun h M hh hM => ?_⟩
    have h1 := integral_rnDeriv_smul (f := h) hac
    simp_rw [smul_eq_mul, mul_comm _ (h _)] at h1
    rw [h1, integral_measure_comp
      (Integrable.of_bound hh.aestronglyMeasurable M (ae_of_all _ hM)),
      integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop) (by simp)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [ENNReal.toReal_ofReal', mul_comm]
  obtain ⟨g₁, hg₁, h₁⟩ := key f (L1.integrable_coeFn f)
  obtain ⟨g₂, hg₂, h₂⟩ := key (fun x => -f x) (L1.integrable_coeFn f).neg
  refine ⟨Integrable.toL1 (g₁ - g₂) (hg₁.sub hg₂), fun h M hh hM => ?_⟩
  have hb : ∀ x, ‖∫ y, h y ∂κ x‖ ≤ M := κ.abs_integral_le_of_abs_le hM
  have hm : AEStronglyMeasurable (fun x => ∫ y, h y ∂κ x) μ :=
    (hh.stronglyMeasurable.integral_kernel (κ := κ)).aestronglyMeasurable
  have i1 : Integrable (fun x => (∫ y, h y ∂κ x) * max (f x) 0) μ :=
    (L1.integrable_coeFn f).pos_part.bdd_mul hm (ae_of_all _ hb)
  have i2 : Integrable (fun x => (∫ y, h y ∂κ x) * max (-f x) 0) μ :=
    (L1.integrable_coeFn f).neg.pos_part.bdd_mul hm (ae_of_all _ hb)
  have i3 : Integrable (fun y => h y * g₁ y) ν :=
    hg₁.bdd_mul hh.aestronglyMeasurable (ae_of_all _ hM)
  have i4 : Integrable (fun y => h y * g₂ y) ν :=
    hg₂.bdd_mul hh.aestronglyMeasurable (ae_of_all _ hM)
  have h3 : ∫ y, h y * Integrable.toL1 (g₁ - g₂) (hg₁.sub hg₂) y ∂ν =
      ∫ y, (h y * g₁ y - h y * g₂ y) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [(hg₁.sub hg₂).coeFn_toL1] with y hy
    rw [hy, Pi.sub_apply, mul_sub]
  rw [h3, integral_sub i3 i4, h₁ h M hh hM, h₂ h M hh hM, ← integral_sub i1 i2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← mul_sub, max_zero_sub_eq_self]

variable [SigmaFinite ν]

/-- **Action of a Markov kernel on integrable densities.** Let `κ` be a Markov kernel such that
`κ ∘ₘ μ` is absolutely continuous with respect to the σ-finite measure `ν`. This linear map from
`L¹(μ)` to `L¹(ν)` sends `f` to the function whose integral against each bounded measurable function
`h` is the integral against `f` of the average of `h` under the kernel. -/
@[no_expose] noncomputable def densityMap (hκ : κ ∘ₘ μ ≪ ν) : Lp ℝ 1 μ →ₗ[ℝ] Lp ℝ 1 ν where
  toFun f := (κ.exists_image_density hκ f).choose
  map_add' f g := by
    refine L1.ext_of_forall_integral_mul_eq fun h hh hM => ?_
    have spec := fun f => (κ.exists_image_density hκ f).choose_spec h 1 hh hM
    rw [spec, integral_congr_ae (g := fun x => (∫ y, h y ∂κ x) * f x + (∫ y, h y ∂κ x) * g x),
      integral_add (κ.integrable_integral_mul f hh hM) (κ.integrable_integral_mul g hh hM),
      ← spec f, ← spec g, ← integral_add (L1.integrable_mul_of_abs_le _ hh hM)
        (L1.integrable_mul_of_abs_le _ hh hM)]
    · refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (κ.exists_image_density hκ f).choose
        (κ.exists_image_density hκ g).choose] with y hy
      rw [hy, Pi.add_apply, mul_add]
    · filter_upwards [Lp.coeFn_add f g] with x hx
      rw [hx, Pi.add_apply, mul_add]
  map_smul' c f := by
    refine L1.ext_of_forall_integral_mul_eq fun h hh hM => ?_
    have spec := fun f => (κ.exists_image_density hκ f).choose_spec h 1 hh hM
    rw [spec, integral_congr_ae (g := fun x => c * ((∫ y, h y ∂κ x) * f x)), integral_const_mul,
      ← spec f, ← integral_const_mul]
    · refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c (κ.exists_image_density hκ f).choose] with y hy
      rw [RingHom.id_apply, hy, Pi.smul_apply, smul_eq_mul]
      ring
    · filter_upwards [Lp.coeFn_smul c f] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
      ring

/-- **Duality for the action on densities.** For a bounded measurable function `h`, the integral of
`h` against the image of a density `f` is the integral against `f` of the average of `h` under the
kernel. -/
theorem integral_mul_densityMap (hκ : κ ∘ₘ μ ≪ ν) (f : Lp ℝ 1 μ) {h : β → ℝ} (hh : Measurable h)
    {M : ℝ} (hM : ∀ y, |h y| ≤ M) :
    ∫ y, h y * κ.densityMap hκ f y ∂ν = ∫ x, (∫ y, h y ∂κ x) * f x ∂μ :=
  (κ.exists_image_density hκ f).choose_spec h M hh hM

theorem densityMap_nonneg (hκ : κ ∘ₘ μ ≪ ν) {f : Lp ℝ 1 μ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ∀ᵐ y ∂ν, 0 ≤ κ.densityMap hκ f y := by
  refine ae_nonneg_of_forall_setIntegral_nonneg (L1.integrable_coeFn _) fun A hA _ => ?_
  rw [← L1.integral_indicator_one_mul hA, κ.integral_mul_densityMap hκ f
    (measurable_const.indicator hA) (L1.abs_indicator_one_le A)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hf] with x hx
  exact mul_nonneg (integral_nonneg fun y => indicator_nonneg (fun _ _ => zero_le_one) y) hx

theorem norm_densityMap_of_nonneg (hκ : κ ∘ₘ μ ≪ ν) {f : Lp ℝ 1 μ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ‖κ.densityMap hκ f‖ = ‖f‖ := by
  have h1 : ∫ y, ‖κ.densityMap hκ f y‖ ∂ν = ∫ y, κ.densityMap hκ f y ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [κ.densityMap_nonneg hκ hf] with y hy
    exact Real.norm_of_nonneg hy
  have h2 : ∫ x, ‖f x‖ ∂μ = ∫ x, f x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    exact Real.norm_of_nonneg hx
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, h1, h2]
  simpa using κ.integral_mul_densityMap hκ f (h := fun _ => 1) measurable_const (M := 1)
    (fun _ => by simp)

theorem norm_densityMap_le (hκ : κ ∘ₘ μ ≪ ν) (f : Lp ℝ 1 μ) : ‖κ.densityMap hκ f‖ ≤ ‖f‖ := by
  refine L1.norm_le_of_forall_integral_mul_le _ fun h hh hM => ?_
  rw [κ.integral_mul_densityMap hκ f hh hM, L1.norm_eq_integral_norm]
  refine integral_mono (κ.integrable_integral_mul f hh hM) (L1.integrable_coeFn f).norm fun x => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (κ.abs_integral_le_of_abs_le hM x)

/-- **The action on a nonnegative density.** The image under the kernel of a measure with
nonnegative density `f` has the image of `f` as its density. -/
theorem comp_withDensity_eq (hκ : κ ∘ₘ μ ≪ ν) {f : Lp ℝ 1 μ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    κ ∘ₘ (μ.withDensity fun x => ENNReal.ofReal (f x)) =
      ν.withDensity fun y => ENNReal.ofReal (κ.densityMap hκ f y) := by
  have hfin : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal (L1.integrable_coeFn f).2
  have hfin2 : IsFiniteMeasure (ν.withDensity fun y => ENNReal.ofReal (κ.densityMap hκ f y)) :=
    isFiniteMeasure_withDensity_ofReal (L1.integrable_coeFn _).2
  ext A hA
  have hA1 : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have h1 : ∀ ρ : Measure β, ρ.real A = ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂ρ := fun ρ =>
    (integral_indicator_one hA).symm
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def, h1, h1, integral_measure_comp
      (Integrable.of_bound hA1.aestronglyMeasurable 1 (ae_of_all _ (L1.abs_indicator_one_le A))),
    integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop) (by simp),
    integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop) (by simp)]
  have h2 : ∫ y, (ENNReal.ofReal (κ.densityMap hκ f y)).toReal • A.indicator (fun _ => (1 : ℝ)) y ∂ν
      = ∫ y, A.indicator (fun _ => (1 : ℝ)) y * κ.densityMap hκ f y ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [κ.densityMap_nonneg hκ hf] with y hy
    rw [ENNReal.toReal_ofReal hy, smul_eq_mul, mul_comm]
  rw [h2, κ.integral_mul_densityMap hκ f hA1 (L1.abs_indicator_one_le A)]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]

end ProbabilityTheory.Kernel

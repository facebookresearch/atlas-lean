/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.StandardErrorSampleSize
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the standard-error versus sample-size diagnostic

A two-observation regression with independent symmetric errors exercises calibrated bounds,
the exact-tolerance identities, Hardy–Weinberg refinement, and the off-band implication.
Additional fixtures use unequal allele frequencies and distinct variant standard errors.
-/

namespace DomainsTest.Biology.StandardErrorSampleSize

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.StandardErrorSampleSizeWanted
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open Domains.Biology.StatisticalGenetics
open scoped InnerProductSpace

private noncomputable def law : PMF (Bool × Bool) := PMF.uniformFintype _
private noncomputable def μ : Measure (Bool × Bool) := law.toMeasure
private noncomputable instance : IsProbabilityMeasure μ := inferInstanceAs
  (IsProbabilityMeasure law.toMeasure)
private def sign (b : Bool) : ℝ := if b then 1 else -1
private def ones : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
private def design : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
private def adjustment : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {ones}
private def errors (ω : Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![sign ω.1, sign ω.2]
private noncomputable def coefficient (ω : Bool × Bool) : ℝ := (sign ω.2 - sign ω.1) / 2
private noncomputable def fitted (ω : Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
  ((sign ω.1 + sign ω.2) / 2) • ones

private theorem error_L2 (i : Fin 2) : MemLp (fun ω => errors ω i) 2 μ := by
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun ⟨a, b⟩ => by
    fin_cases i <;> cases a <;> cases b <;> norm_num [errors, sign]

private theorem error_covariance (i l : Fin 2) :
    covariance (fun ω => errors ω i) (fun ω => errors ω l) μ =
      if i = l then 1 else 0 := by
  rw [covariance_eq_sub (error_L2 i) (error_L2 l)]
  change (∫ ω, errors ω i * errors ω l ∂law.toMeasure) -
    (∫ ω, errors ω i ∂law.toMeasure) * (∫ ω, errors ω l ∂law.toMeasure) = _
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum, PMF.integral_eq_sum]
  fin_cases i <;> fin_cases l <;>
    norm_num [law, PMF.uniformFintype_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      errors, sign]

private theorem residual_design : design = design - adjustment.starProjection design := by
  have h : design ∈ adjustmentᗮ := by
    rw [adjustment, Submodule.mem_orthogonal_singleton_iff_inner_left]
    norm_num [ones, design, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr h, sub_zero]

private theorem design_nonzero : design ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
  norm_num [design] at h0

private theorem intercept_mem : WithLp.toLp 2 (fun _ : Fin 2 => (1 : ℝ)) ∈ adjustment := by
  have h : WithLp.toLp 2 (fun _ : Fin 2 => (1 : ℝ)) = ones := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  rw [h]
  exact Submodule.mem_span_singleton_self ones

private theorem fit_mem (ω : Bool × Bool) : fitted ω ∈ adjustment :=
  adjustment.smul_mem _ (Submodule.mem_span_singleton_self ones)

private theorem normal_equations (ω : Bool × Bool) :
    errors ω - fitted ω - coefficient ω • design ∈
      (adjustment ⊔ Submodule.span ℝ {design})ᗮ := by
  have h : errors ω - fitted ω - coefficient ω • design = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [errors, fitted, coefficient, ones, design] <;> ring
  rw [h]
  exact Submodule.zero_mem _

private theorem diagnostic (g c δ : ℝ) (hg : 0 < g) (hc : 0 < c)
    (hδ : 0 ≤ δ) (hδlt : δ < 1) :
    (type_of% (standardError_sampleSize_diagnostic 1 2 (by decide) μ (fun _ => 2) (fun _ _ => 2)
    (by intros; decide) (by intros; decide) (by intros; decide)
    (by intro _; exact ⟨0, rfl⟩)
    (fun _ _ => design) (fun _ _ => design) (fun _ _ => adjustment)
    (fun _ _ => intercept_mem) (fun _ _ => residual_design) (fun _ _ => design_nonzero)
    (fun _ _ => 0) (fun _ _ => errors) (fun _ _ => errors) (fun _ _ => fitted)
    (fun _ _ => coefficient) (by intros; simp) (fun _ _ => fit_mem)
    (fun _ _ => normal_equations) (fun _ _ => 1) (fun _ _ => g)
    (fun _ _ => error_L2) (fun _ _ => error_covariance) (fun _ _ => hg)
    1 c δ (by norm_num) hc hδ hδlt)) :=
  standardError_sampleSize_diagnostic 1 2 (by decide) μ (fun _ => 2) (fun _ _ => 2)
    (by intros; decide) (by intros; decide) (by intros; decide)
    (by intro _; exact ⟨0, rfl⟩)
    (fun _ _ => design) (fun _ _ => design) (fun _ _ => adjustment)
    (fun _ _ => intercept_mem) (fun _ _ => residual_design) (fun _ _ => design_nonzero)
    (fun _ _ => 0) (fun _ _ => errors) (fun _ _ => errors) (fun _ _ => fitted)
    (fun _ _ => coefficient) (by intros; simp) (fun _ _ => fit_mem)
    (fun _ _ => normal_equations) (fun _ _ => 1) (fun _ _ => g)
    (fun _ _ => error_L2) (fun _ _ => error_covariance) (fun _ _ => hg)
    1 c δ (by norm_num) hc hδ hδlt

private theorem two_median (a : ℝ) :
    Multiset.midpointMedian ((List.ofFn (fun _ : Fin 2 => a) : List ℝ) : Multiset ℝ) = a := by
  have hs : (([a, a] : List ℝ) : Multiset ℝ).sort (· ≤ ·) = [a, a] := by
    apply List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (by simp)
    exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
  rw [Multiset.midpointMedian_eq_sorted]
  norm_num [List.ofFn_succ, hs]

private theorem median_SE :
    Multiset.midpointMedian
      ((List.ofFn (fun _ : Fin 2 => Real.sqrt (variance coefficient μ)) : List ℝ) : Multiset ℝ) =
      Real.sqrt (1 / 2 : ℝ) := by
  have hv := ((diagnostic 1 1 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 0 0).2.2
  norm_num [design, Fin.sum_univ_two] at hv
  rw [two_median, hv]

private theorem calibrated (δ : ℝ) (hδ : 0 ≤ δ) :
    Multiset.midpointMedian
      ((List.ofFn (fun _ : Fin 2 => (Real.sqrt (1 : ℝ))⁻¹) : List ℝ) : Multiset ℝ) = 1 ∧
    ∀ _ : Fin 2, RelativeClose δ 1 1 ∧
      RelativeClose δ (∑ i : Fin 2, (design i) ^ 2) (2 * 1) ∧
      RelativeClose δ 2 2 := by
  constructor
  · rw [two_median]
    norm_num
  · intro _
    norm_num [RelativeClose, design, Fin.sum_univ_two]
    exact hδ

example :
    (1 - (1 / 4 : ℝ)) / (1 + 1 / 4) ^ 2 * (1 / (2 * 1)) ≤
        (Real.sqrt (variance coefficient μ)) ^ 2 ∧
      (Real.sqrt (variance coefficient μ)) ^ 2 ≤
        (1 + (1 / 4 : ℝ)) / (1 - 1 / 4) ^ 2 * (1 / (2 * 1)) := by
  exact (((diagnostic 1 1 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2 0).1 (calibrated _ (by norm_num))).1 0

example :
    let L := (1 - (1 / 4 : ℝ)) / (1 + 1 / 4) ^ 2
    let U := (1 + (1 / 4 : ℝ)) / (1 - 1 / 4) ^ 2
    let med := Real.sqrt (variance coefficient μ)
    (Real.sqrt L * Real.sqrt (1 / 2 : ℝ) * 1 ≤ med ∧
      med ≤ Real.sqrt U * Real.sqrt (1 / 2 : ℝ) * 1) ∧
    (Real.sqrt 2 / Real.sqrt U ≤ 1 * Real.sqrt 1 / med ∧
      1 * Real.sqrt 1 / med ≤ Real.sqrt 2 / Real.sqrt L) ∧
    ((1 * Real.sqrt 1)⁻¹ * Real.sqrt 2 / Real.sqrt U ≤ med⁻¹ ∧
      med⁻¹ ≤ (1 * Real.sqrt 1)⁻¹ * Real.sqrt 2 / Real.sqrt L) := by
  have h := (((diagnostic 1 1 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2 0).1 (calibrated _ (by norm_num))).2
  simp only [two_median, Nat.cast_ofNat] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

example :
    Multiset.midpointMedian
      ((List.ofFn (fun _ : Fin 2 => Real.sqrt (variance coefficient μ)) : List ℝ) : Multiset ℝ) =
        Real.sqrt (1 / 2 : ℝ) ∧
      1 * Real.sqrt 1 / Real.sqrt (variance coefficient μ) = Real.sqrt 2 ∧
      (Real.sqrt (variance coefficient μ))⁻¹ = (1 * Real.sqrt 1)⁻¹ * Real.sqrt 2 := by
  have h := (((diagnostic 1 1 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2 0).1 (calibrated _ (by norm_num))).2.2.2.2 rfl
  simpa only [two_median, Nat.cast_ofNat, one_mul, mul_one] using h

private theorem frequency_true : (gamete law true).toReal = 1 / 2 := by
  norm_num [gamete_apply, law, PMF.uniformFintype_apply, Fintype.sum_bool]
  have hfin : (2⁻¹ * (2 * 4⁻¹) : ENNReal) ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · norm_num
    · apply ENNReal.mul_ne_top <;> norm_num
  rw [ENNReal.toReal_add hfin hfin]
  norm_num

private theorem frequency_false : (gamete law false).toReal = 1 / 2 := by
  have h := freq_true_add_freq_false law
  rw [frequency_true] at h
  linarith

private theorem offspring_allele_variance :
    variance (fun g => (PolygenicTransmission.alleleCount g : ℝ))
      (offspring law).toMeasure = 1 / 2 := by
  have h := (diagnostic 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1 law
  norm_num [frequency_true, frequency_false] at h
  exact h

private theorem inverse_sqrt_half : (Real.sqrt (1 / 2 : ℝ))⁻¹ = Real.sqrt 2 := by
  rw [← Real.sqrt_inv]
  norm_num

example :
    Multiset.midpointMedian
      ((List.ofFn (fun _ : Fin 2 => (Real.sqrt (1 / 2 : ℝ))⁻¹) : List ℝ) : Multiset ℝ) =
        Real.sqrt 2 := by
  have h := (diagnostic (1 / 2) (Real.sqrt 2) 0 (by norm_num) (by positivity)
    (by norm_num) (by norm_num)).2.2.1 0 (fun _ => law)
    (fun _ => offspring_allele_variance.symm)
  exact h.trans (by
    rw [two_median]
    norm_num only [frequency_true, frequency_false, min_self]
    convert inverse_sqrt_half using 2)

example :
    ∃ _ : Fin 2, ¬ RelativeClose 0 (∑ i : Fin 2, (design i) ^ 2) (2 * (1 / 2)) := by
  have hd := (diagnostic (1 / 2) (Real.sqrt 2) 0 (by norm_num) (by positivity)
    (by norm_num) (by norm_num)).2.2.2 0
  have hm : Multiset.midpointMedian
      ((List.ofFn (fun _ : Fin 2 => Real.sqrt (variance coefficient μ)) : List ℝ) : Multiset ℝ) =
        Real.sqrt (1 / 2 : ℝ) := median_SE
  have hoff : ¬ ((Real.sqrt 2 * Real.sqrt 1)⁻¹ * Real.sqrt (2 : ℝ) / Real.sqrt 1 ≤
      (Real.sqrt (1 / 2 : ℝ))⁻¹ ∧
      (Real.sqrt (1 / 2 : ℝ))⁻¹ ≤
        (Real.sqrt 2 * Real.sqrt 1)⁻¹ * Real.sqrt (2 : ℝ) / Real.sqrt 1) := by
    have h2 : 0 < Real.sqrt 2 := by positivity
    have hs : 1 < Real.sqrt 2 := by
      simpa using Real.sqrt_lt_sqrt (by norm_num : 0 ≤ (1 : ℝ)) (by norm_num : (1 : ℝ) < 2)
    simp only [inverse_sqrt_half, Real.sqrt_one, mul_one, div_one,
      inv_mul_cancel₀ (ne_of_gt h2)]
    exact fun h => hs.not_ge h.2
  have h := hd.2 (by simpa only [hm, Nat.cast_ofNat, sub_zero, add_zero, one_pow,
    one_div_one] using hoff)
  rcases h with h | ⟨j, h | h | h⟩
  · exfalso
    apply h
    rw [two_median]
    exact inverse_sqrt_half
  · norm_num [RelativeClose] at h
  · exact ⟨j, by simpa using h⟩
  · norm_num [RelativeClose] at h

private noncomputable def skewLaw : PMF (Bool × Bool) :=
  PMF.ofFintype
    (fun g => if g = (true, true) then 1 / 4 else if g = (false, false) then 3 / 4 else 0)
    (by
      norm_num [Fintype.sum_prod_type, Fintype.sum_bool, div_eq_mul_inv]
      calc
        _ = (4 : ENNReal) * 4⁻¹ := by ring
        _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

private theorem skew_frequency_true : (gamete skewLaw true).toReal = 1 / 4 := by
  norm_num [gamete_apply, skewLaw, PMF.ofFintype_apply, Fintype.sum_bool]
  have hfin : (2⁻¹ * 4⁻¹ : ENNReal) ≠ ⊤ := by
    apply ENNReal.mul_ne_top <;> norm_num
  rw [ENNReal.toReal_add hfin hfin]
  norm_num

private theorem skew_frequency_false : (gamete skewLaw false).toReal = 3 / 4 := by
  have h := freq_true_add_freq_false skewLaw
  rw [skew_frequency_true] at h
  linarith

example : min (gamete skewLaw true).toReal (gamete skewLaw false).toReal = 1 / 4 := by
  norm_num [skew_frequency_true, skew_frequency_false]

example : hwDeviation skewLaw = 3 / 16 := by
  rw [hwDeviation, skew_frequency_true]
  norm_num [skewLaw, PMF.ofFintype_apply]

private theorem skew_offspring_variance :
    variance (fun g => (PolygenicTransmission.alleleCount g : ℝ))
      (offspring skewLaw).toMeasure = 3 / 8 := by
  have h := (diagnostic 1 1 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.1 skewLaw
  norm_num [skew_frequency_true, skew_frequency_false] at h
  exact h

example :
    Multiset.midpointMedian
      ((List.ofFn (fun _ : Fin 2 => (Real.sqrt (3 / 8 : ℝ))⁻¹) : List ℝ) : Multiset ℝ) =
        (Real.sqrt (2 * (1 / 4 : ℝ) * (3 / 4)))⁻¹ := by
  have h := (diagnostic (3 / 8) 1 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.2.1 0 (fun _ => skewLaw)
    (fun _ => skew_offspring_variance.symm)
  simpa only [skew_frequency_true, skew_frequency_false, two_median,
    min_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4),
    show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num] using h

private def variant_scale (j : Fin 2) : ℝ := if j = 0 then 1 else 2
private def variant_design (j : Fin 2) : EuclideanSpace ℝ (Fin 2) := variant_scale j • design
private noncomputable def variant_coefficient (j : Fin 2) (ω : Bool × Bool) : ℝ :=
  coefficient ω / variant_scale j

private theorem variant_residual (j : Fin 2) :
    variant_design j = variant_design j - adjustment.starProjection (variant_design j) := by
  have h : variant_design j ∈ adjustmentᗮ := by
    rw [variant_design]
    apply Submodule.smul_mem
    rw [adjustment, Submodule.mem_orthogonal_singleton_iff_inner_left]
    norm_num [ones, design, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr h, sub_zero]

private theorem variant_nonzero (j : Fin 2) : variant_design j ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
  fin_cases j <;> norm_num [variant_design, variant_scale, design] at h0

private theorem variant_normal (j : Fin 2) (ω : Bool × Bool) :
    errors ω - fitted ω - variant_coefficient j ω • variant_design j ∈
      (adjustment ⊔ Submodule.span ℝ {variant_design j})ᗮ := by
  have h : errors ω - fitted ω - variant_coefficient j ω • variant_design j = 0 := by
    apply PiLp.ext
    intro i
    fin_cases j <;> fin_cases i <;>
      simp [errors, fitted, variant_coefficient, variant_design, variant_scale,
        coefficient, ones, design] <;> ring
  rw [h]
  exact Submodule.zero_mem _

private theorem varying_diagnostic (g : Fin 2 → ℝ) (c δ : ℝ) (hg : ∀ j, 0 < g j)
    (hc : 0 < c) (hδ : 0 ≤ δ) (hδlt : δ < 1) :
    (type_of% (standardError_sampleSize_diagnostic 1 2 (by decide) μ (fun _ => 2) (fun _ _ => 2)
    (by intros; decide) (by intros; decide) (by intros; decide)
    (by intro _; exact ⟨0, rfl⟩)
    (fun _ => variant_design) (fun _ => variant_design) (fun _ _ => adjustment)
    (fun _ _ => intercept_mem) (fun _ => variant_residual) (fun _ => variant_nonzero)
    (fun _ _ => 0) (fun _ _ => errors) (fun _ _ => errors) (fun _ _ => fitted)
    (fun _ => variant_coefficient) (by intros; simp) (fun _ _ => fit_mem)
    (fun _ => variant_normal) (fun _ _ => 1) (fun _ => g)
    (fun _ _ => error_L2) (fun _ _ => error_covariance) (fun _ => hg)
    1 c δ (by norm_num) hc hδ hδlt)) :=
  standardError_sampleSize_diagnostic 1 2 (by decide) μ (fun _ => 2) (fun _ _ => 2)
    (by intros; decide) (by intros; decide) (by intros; decide)
    (by intro _; exact ⟨0, rfl⟩)
    (fun _ => variant_design) (fun _ => variant_design) (fun _ _ => adjustment)
    (fun _ _ => intercept_mem) (fun _ => variant_residual) (fun _ => variant_nonzero)
    (fun _ _ => 0) (fun _ _ => errors) (fun _ _ => errors) (fun _ _ => fitted)
    (fun _ => variant_coefficient) (by intros; simp) (fun _ _ => fit_mem)
    (fun _ => variant_normal) (fun _ _ => 1) (fun _ => g)
    (fun _ _ => error_L2) (fun _ _ => error_covariance) (fun _ => hg)
    1 c δ (by norm_num) hc hδ hδlt

private def variant_variance (j : Fin 2) : ℝ := if j = 0 then 1 else 4

private theorem variant_variance_pos (j : Fin 2) : 0 < variant_variance j := by
  fin_cases j <;> norm_num [variant_variance]

private theorem pair_median (a b : ℝ) :
    Multiset.midpointMedian (([a, b] : List ℝ) : Multiset ℝ) = (a + b) / 2 := by
  by_cases h : a ≤ b
  · simp [Multiset.midpointMedian_eq_sorted, h]
  · simp [Multiset.midpointMedian_eq_sorted, h, add_comm]

private theorem varying_calibrated (δ : ℝ) (hδ : 0 ≤ δ) :
    Multiset.midpointMedian
      ((List.ofFn (fun j => (Real.sqrt (variant_variance j))⁻¹) : List ℝ) : Multiset ℝ) =
        3 / 4 ∧
      ∀ j, RelativeClose δ 1 1 ∧
        RelativeClose δ (∑ i : Fin 2, (variant_design j i) ^ 2)
          (2 * variant_variance j) ∧ RelativeClose δ 2 2 := by
  constructor
  · have hs : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have h := pair_median 1 (1 / 2)
    norm_num at h
    simpa [variant_variance, List.ofFn_succ, hs] using h
  · intro j
    fin_cases j <;>
      norm_num [RelativeClose, variant_variance, variant_design, variant_scale,
        design, Fin.sum_univ_two] <;> exact hδ

private theorem variant_coefficient_variance (j : Fin 2) :
    variance (variant_coefficient j) μ = if j = 0 then 1 / 2 else 1 / 8 := by
  have h := ((varying_diagnostic variant_variance (3 / 4) 0 variant_variance_pos
    (by norm_num) (by norm_num) (by norm_num)).1 0 j).2.2
  fin_cases j <;>
    norm_num [variant_design, variant_scale, design, Fin.sum_univ_two] at h <;> exact h

example : Real.sqrt (variance (variant_coefficient 1) μ) <
    Real.sqrt (variance (variant_coefficient 0) μ) := by
  rw [variant_coefficient_variance, variant_coefficient_variance]
  norm_num only [Fin.one_eq_zero_iff, Fin.reduceEq, ite_false, ite_true]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem varying_median_SE :
    Multiset.midpointMedian
      ((List.ofFn (fun j => Real.sqrt (variance (variant_coefficient j) μ)) : List ℝ) :
        Multiset ℝ) = (Real.sqrt (1 / 2 : ℝ) + Real.sqrt (1 / 8 : ℝ)) / 2 := by
  simpa [List.ofFn_succ, variant_coefficient_variance, Fin.succ] using
      pair_median (Real.sqrt (1 / 2 : ℝ)) (Real.sqrt (1 / 8 : ℝ))

example :
    let L := (1 - (1 / 4 : ℝ)) / (1 + 1 / 4) ^ 2
    let U := (1 + (1 / 4 : ℝ)) / (1 - 1 / 4) ^ 2
    let med := (Real.sqrt (1 / 2 : ℝ) + Real.sqrt (1 / 8 : ℝ)) / 2
    (∀ j, L * (1 / (2 * variant_variance j)) ≤
        (Real.sqrt (variance (variant_coefficient j) μ)) ^ 2 ∧
      (Real.sqrt (variance (variant_coefficient j) μ)) ^ 2 ≤
        U * (1 / (2 * variant_variance j))) ∧
    (Real.sqrt L * Real.sqrt (1 / 2 : ℝ) * (3 / 4) ≤ med ∧
      med ≤ Real.sqrt U * Real.sqrt (1 / 2 : ℝ) * (3 / 4)) ∧
    (Real.sqrt 2 / Real.sqrt U ≤ (3 / 4) * Real.sqrt 1 / med ∧
      (3 / 4) * Real.sqrt 1 / med ≤ Real.sqrt 2 / Real.sqrt L) ∧
    (((3 / 4) * Real.sqrt 1)⁻¹ * Real.sqrt 2 / Real.sqrt U ≤ med⁻¹ ∧
      med⁻¹ ≤ ((3 / 4) * Real.sqrt 1)⁻¹ * Real.sqrt 2 / Real.sqrt L) := by
  have h := (((varying_diagnostic variant_variance (3 / 4) (1 / 4) variant_variance_pos
    (by norm_num) (by norm_num) (by norm_num)).2.2.2 0).1
    (varying_calibrated _ (by norm_num)))
  simp only [varying_median_SE, Nat.cast_ofNat] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

example :
    let med := (Real.sqrt (1 / 2 : ℝ) + Real.sqrt (1 / 8 : ℝ)) / 2
    med = Real.sqrt (1 / 2 : ℝ) * (3 / 4) ∧
      (3 / 4) * Real.sqrt 1 / med = Real.sqrt 2 ∧
      med⁻¹ = ((3 / 4) * Real.sqrt 1)⁻¹ * Real.sqrt 2 := by
  have h := (((varying_diagnostic variant_variance (3 / 4) 0 variant_variance_pos
    (by norm_num) (by norm_num) (by norm_num)).2.2.2 0).1
    (varying_calibrated _ (by norm_num))).2.2.2.2 rfl
  simpa only [varying_median_SE, Nat.cast_ofNat] using h

private noncomputable def hwe_variance (j : Fin 2) : ℝ := if j = 0 then 3 / 8 else 1 / 2
private noncomputable def hwe_law (j : Fin 2) : PMF (Bool × Bool) :=
  if j = 0 then skewLaw else law

example :
    Multiset.midpointMedian
      ((List.ofFn (fun j => (Real.sqrt (hwe_variance j))⁻¹) : List ℝ) : Multiset ℝ) =
        ((Real.sqrt (3 / 8 : ℝ))⁻¹ + (Real.sqrt (1 / 2 : ℝ))⁻¹) / 2 := by
  have hg (j : Fin 2) : 0 < hwe_variance j := by
    fin_cases j <;> norm_num [hwe_variance]
  have hG (j : Fin 2) : hwe_variance j =
      variance (fun g => (PolygenicTransmission.alleleCount g : ℝ))
        (offspring (hwe_law j)).toMeasure := by
    fin_cases j
    · exact skew_offspring_variance.symm
    · exact offspring_allele_variance.symm
  have h := (varying_diagnostic hwe_variance 1 0 hg (by norm_num) (by norm_num)
    (by norm_num)).2.2.1 0 hwe_law hG
  have hp (j : Fin 2) : min (gamete (hwe_law j) true).toReal
      (gamete (hwe_law j) false).toReal = if j = 0 then 1 / 4 else 1 / 2 := by
    fin_cases j <;>
      norm_num [hwe_law, skew_frequency_true, skew_frequency_false,
        frequency_true, frequency_false]
  dsimp only at h
  norm_num only [hp, List.ofFn_succ, List.ofFn_zero, Fin.reduceEq, Fin.succ_ne_zero,
    ite_true, ite_false] at h
  calc
    _ = Multiset.midpointMedian
      (([(Real.sqrt (3 / 8 : ℝ))⁻¹, (Real.sqrt (1 / 2 : ℝ))⁻¹] : List ℝ) :
        Multiset ℝ) := h
    _ = _ := pair_median _ _

end DomainsTest.Biology.StandardErrorSampleSize

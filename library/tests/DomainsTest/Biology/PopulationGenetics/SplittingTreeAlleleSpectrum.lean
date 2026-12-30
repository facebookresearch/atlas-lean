/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SplittingTreeAlleleSpectrum

/-!
# Tests for the expected allelic frequency spectrum of a splitting tree

* The four formulas are evaluated on the Yule tree with neutral mutations: infinite lifetimes,
  birth rate `1` and mutation rate `1`. Its scale function is `W = exp`, its clonal scale function
  is `x ↦ 1 + x`, and its Malthusian parameter is `1`.
* For an arbitrary lifetime law, the law of the number of carriers of the ancestral allele has a
  geometric tail of ratio `1 - 1 / clonalScale W ν t`.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
open Domains.Biology.PopulationGenetics.SplittingTree
open WantedExt.Biology.PopulationGenetics.SplittingTreeAlleleSpectrumWanted

namespace DomainsTest.Biology.PopulationGenetics.SplittingTreeAlleleSpectrum

private theorem laplaceExponent_yule (x : ℝ) :
    laplaceExponent (ENNReal.ofReal 1 • Measure.dirac ∞) x = x - 1 := by
  simp [laplaceExponent]

private theorem isScaleFunction_exp :
    IsScaleFunction (ENNReal.ofReal 1 • Measure.dirac ∞) Real.exp := by
  refine ⟨Real.continuous_exp.continuousOn, fun x _ hx => ?_⟩
  have h1 : 1 < x := by
    have h := hx x le_rfl
    rw [laplaceExponent_yule] at h
    linarith
  have h2 : ((1 - x : ℝ) : ℂ).re < 0 := by
    rw [Complex.ofReal_re]
    linarith
  have h3 : (fun t : ℝ => Complex.exp (-(x : ℂ) * (t : ℂ)) • ((Real.exp t : ℝ) : ℂ)) =
      fun t : ℝ => Complex.exp (((1 - x : ℝ) : ℂ) * (t : ℂ)) := by
    funext t
    rw [Complex.ofReal_exp, smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · unfold LaplaceConvergent
    rw [h3]
    exact integrableOn_exp_mul_complex_Ioi h2 0
  · unfold laplace
    rw [h3, integral_exp_mul_complex_Ioi h2 0, laplaceExponent_yule, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_div]
    congr 1
    rw [← neg_sub x 1, neg_div_neg_eq]

private theorem clonalScale_exp (x : ℝ) : clonalScale Real.exp 1 x = 1 + x := by
  have h : ∀ y : ℝ, Real.exp y * Real.exp (-(1 * y)) = 1 := fun y => by
    rw [← Real.exp_add, one_mul, add_neg_cancel, Real.exp_zero]
  unfold clonalScale
  rw [mul_comm (Real.exp _), h]
  simp only [h]
  simp

private theorem isGreatest_yule :
    IsGreatest {x | 0 ≤ x ∧ laplaceExponent (ENNReal.ofReal 1 • Measure.dirac ∞) x = 0} 1 := by
  simp only [laplaceExponent_yule]
  exact ⟨⟨zero_le_one, sub_self 1⟩, fun x hx => (sub_eq_zero.1 hx.2).le⟩

private theorem deriv_yule :
    deriv (laplaceExponent (ENNReal.ofReal 1 • Measure.dirac ∞)) 1 = 1 := by
  rw [show laplaceExponent (ENNReal.ofReal 1 • Measure.dirac ∞) = fun x => x - 1 from
    funext laplaceExponent_yule]
  simp

private theorem ratio {x : ℝ} (hx : 0 ≤ x) : 1 - 1 / (1 + x) = x / (1 + x) := by
  have : 1 + x ≠ 0 := by linarith
  field_simp
  ring

/-- The law of the Yule tree of birth rate `1` with mutations at rate `1`. -/
private noncomputable abbrev yule : Measure Sample :=
  measure (Measure.dirac ∞) (b := 1) (ν := 1) one_pos one_pos

-- Part 1: the expected number of derived alleles with `k + 1` carriers, given survival.
example {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ∫ ω, (derivedAlleleCount ω t (k + 1) : ℝ) ∂yule[|{ω | popSize ω t ≠ 0}] =
      Real.exp t * ∫ x in 0..t, Real.exp (-x) / (1 + x) ^ 2 * (x / (1 + x)) ^ k := by
  have H := expected_alleleSpectrum (Measure.dirac ∞) (by simp) (b := 1) (ν := 1) one_pos one_pos
    isScaleFunction_exp
  rw [H.1 t ht (k + 1) (Nat.le_add_left 1 k)]
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le ht] at hx
  simp only [clonalScale_exp, ratio hx.1, one_mul, Nat.add_sub_cancel]

-- Part 2: at time `1`, exactly two individuals carry the ancestral allele with probability `1/8`.
example : (yule[|{ω | popSize ω 1 ≠ 0}]).real {ω | ancestralCount ω 1 = 2} = 1 / 8 := by
  have H := expected_alleleSpectrum (Measure.dirac ∞) (by simp) (b := 1) (ν := 1) one_pos one_pos
    isScaleFunction_exp
  rw [H.2.1 1 zero_le_one 2 one_le_two, clonalScale_exp, one_mul, ← Real.exp_add]
  norm_num

-- Part 3: at time `2`, three living individuals have `3 e⁻²` ancestral carriers on average.
example : ∫ ω, (ancestralCount ω 2 : ℝ) ∂yule[|{ω | popSize ω 2 = 3}] = 3 * Real.exp (-2) := by
  have H := expected_alleleSpectrum (Measure.dirac ∞) (by simp) (b := 1) (ν := 1) one_pos one_pos
    isScaleFunction_exp
  rw [H.2.2.1 2 two_pos 3 (by norm_num), one_mul]
  norm_num

-- Part 4: the expected number of derived alleles with two carriers grows like `eᵗ`.
example : Tendsto (fun t => Real.exp (-t) * ∫ ω, (derivedAlleleCount ω t 2 : ℝ) ∂yule) atTop
    (𝓝 (∫ x in Ioi 0, Real.exp (-x) / (1 + x) ^ 2 * (x / (1 + x)))) := by
  have H := expected_alleleSpectrum (Measure.dirac ∞) (by simp) (b := 1) (ν := 1) one_pos one_pos
    isScaleFunction_exp
  have h := H.2.2.2 1 one_pos isGreatest_yule 2 one_le_two
  have h1 : ∫ x in Ioi 0, 1 * Real.exp (-(1 * x)) / clonalScale Real.exp 1 x ^ 2 *
      (1 - 1 / clonalScale Real.exp 1 x) ^ (2 - 1) =
      ∫ x in Ioi 0, Real.exp (-x) / (1 + x) ^ 2 * (x / (1 + x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [clonalScale_exp, ratio (le_of_lt hx), one_mul, Nat.add_one_sub_one, pow_one]
  rw [h1, deriv_yule, one_mul, one_mul, div_one] at h
  simpa only [one_mul] using h

/-- For any lifetime law, the number of carriers of the ancestral allele has a geometric tail. -/
theorem ancestralCount_ratio (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] (hPV : PV {0} = 0)
    {b ν : ℝ} (hb : 0 < b) (hν : 0 < ν) {W : ℝ → ℝ}
    (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ((measure PV hb hν)[|{ω | popSize ω t ≠ 0}]).real {ω | ancestralCount ω t = k + 2} =
      (1 - 1 / clonalScale W ν t) *
        ((measure PV hb hν)[|{ω | popSize ω t ≠ 0}]).real {ω | ancestralCount ω t = k + 1} := by
  have h := (expected_alleleSpectrum PV hPV hb hν hW).2.1 t ht
  rw [h (k + 2) (by omega), h (k + 1) (by omega), Nat.add_sub_cancel, Nat.add_succ_sub_one,
    pow_succ]
  ring

end DomainsTest.Biology.PopulationGenetics.SplittingTreeAlleleSpectrum

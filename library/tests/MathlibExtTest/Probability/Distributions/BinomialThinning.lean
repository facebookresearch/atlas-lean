/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialThinning
import Mathlib.Tactic.NormNum

/-! # Regressions for binomial thinning of count distributions -/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace MathlibExtTest.Probability.Distributions.BinomialThinning

/-- The retention probability `1/2`. -/
noncomputable def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

theorem toNNReal_half : unitInterval.toNNReal half = 1 / 2 := by
  apply NNReal.eq
  norm_num [half]

/-! ### Poisson thinning -/

-- `Poisson(2)` thinned with probability `1/2` is exactly `Poisson(1)`.
example : binomialThinning half (poissonMeasure 2) = poissonMeasure 1 := by
  rw [binomialThinning_poissonMeasure, toNNReal_half]
  norm_num

-- Its zero class is `e^{-1}`, not the `e^{-2}` of the unthinned law: thinning changes the law.
example : binomialThinning half (poissonMeasure 2) {0} = ENNReal.ofReal (Real.exp (-1)) := by
  rw [binomialThinning_poissonMeasure, toNNReal_half, poissonMeasure_singleton]
  norm_num

example : binomialThinning half (poissonMeasure 2) ≠ poissonMeasure 2 := by
  intro h
  have h0 := congrArg (fun ν : Measure ℕ => ν {0}) h
  simp only [binomialThinning_poissonMeasure, toNNReal_half, poissonMeasure_singleton] at h0
  norm_num at h0
  rw [ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le,
    Real.exp_eq_exp] at h0
  norm_num at h0

-- Endpoints: keeping every item leaves the law unchanged, keeping none gives `Poisson(0)`, and
-- rate zero stays rate zero.
example (a : ℝ≥0) : binomialThinning 1 (poissonMeasure a) = poissonMeasure a := by
  rw [binomialThinning_poissonMeasure]
  congr 1
  apply NNReal.eq
  simp

example (a : ℝ≥0) : binomialThinning 0 (poissonMeasure a) = poissonMeasure 0 := by
  rw [binomialThinning_poissonMeasure]
  congr 1
  apply NNReal.eq
  simp

example (b : I) : binomialThinning b (poissonMeasure 0) = poissonMeasure 0 := by
  rw [binomialThinning_poissonMeasure, mul_zero]

-- The random-variable form on the canonical joint space of `(y, ỹ)`.
example :
    HasLaw (Prod.snd : ℕ × ℕ → ℕ) (poissonMeasure 1)
      (poissonMeasure 2 ⊗ₘ binomialKernel half) := by
  have h := hasLaw_binomialThinning (Y := Prod.fst) (Z := Prod.snd)
    (P := poissonMeasure 2 ⊗ₘ binomialKernel half) HasLaw.id
  rw [binomialThinning_poissonMeasure, toNNReal_half] at h
  norm_num at h
  exact h

/-! ### Negative binomial thinning -/

-- Size `1` and mean `2`, thinned with probability `1/2`: size `1` and mean `1`.
example : binomialThinning half (negBinomialMeasure 1 2) = negBinomialMeasure 1 1 := by
  rw [binomialThinning_negBinomialMeasure one_pos (by norm_num)]
  norm_num [half]

-- Exact masses of the thinned law: `P(ỹ = 0) = 1/2` and `P(ỹ = 1) = 1/4`.
example : binomialThinning half (negBinomialMeasure 1 2) {0} = ENNReal.ofReal (1 / 2) := by
  rw [binomialThinning_negBinomialMeasure one_pos (by norm_num), negBinomialMeasure_singleton,
    negBinomialReal_zero]
  norm_num [half]

example : binomialThinning half (negBinomialMeasure 1 2) {1} = ENNReal.ofReal (1 / 4) := by
  rw [binomialThinning_negBinomialMeasure one_pos (by norm_num), negBinomialMeasure_singleton]
  norm_num [half, negBinomialReal]

-- The thinning sum at `k = 0`: `∑ₙ NB(n; 1, 2) (1/2)ⁿ = NB(0; 1, 1) = 1/2`.
example : HasSum (fun n : ℕ => negBinomialReal 1 2 n * (1 / 2 : ℝ) ^ n) (1 / 2) := by
  have h := hasSum_negBinomialReal_mul_binomial one_pos (by norm_num : (0 : ℝ) ≤ 2) half 0
  norm_num [half, negBinomialReal_zero] at h
  convert h using 1

/-! ### Mixtures and means -/

-- A two-component mixture: each component's mean is halved, the weights are kept.
example :
    binomialThinning half
        (Measure.sum fun i : Bool => (1 / 2 : ℝ≥0∞) • negBinomialMeasure 1 (if i then 2 else 4)) =
      Measure.sum fun i : Bool =>
        (1 / 2 : ℝ≥0∞) • negBinomialMeasure 1 (if i then 1 else 2) := by
  rw [binomialThinning_sum_smul_negBinomialMeasure half _ (fun _ => one_pos)
    (fun i => by cases i <;> norm_num)]
  congr 1
  funext i
  cases i <;> norm_num [half]

-- A deterministic count `y = 4` thinned with probability `1/2` has mean `2`.
example : ∫⁻ k, (k : ℝ≥0∞) ∂binomialThinning half (Measure.dirac 4) = 2 := by
  rw [lintegral_binomialThinning, lintegral_dirac]
  have h : ENNReal.ofReal (half : ℝ) = 2⁻¹ := by
    rw [show (half : ℝ) = 2⁻¹ by norm_num [half], ENNReal.ofReal_inv_of_pos two_pos]
    norm_num
  rw [h]
  norm_num
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero
    ENNReal.ofNat_ne_top, one_mul]

-- Binomial symmetry at `p = 1/2`, where `σ p = p`: `2 - D` has the law of `D`.
example : (binomial 2 half).map (fun d => 2 - d) = binomial 2 half := by
  rw [map_sub_binomial]
  congr 1
  ext
  norm_num [half, unitInterval.coe_symm_eq]

-- Missing each of `4` items with probability `1/2` keeps the binomially thinned count.
example : (Measure.dirac 4 ⊗ₘ binomialKernel half).map (fun x => x.1 - x.2) =
    binomialThinning (σ half) (Measure.dirac 4) :=
  map_sub_compProd_binomialKernel half (Measure.dirac 4)

end MathlibExtTest.Probability.Distributions.BinomialThinning

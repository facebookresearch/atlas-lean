/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.BrownianMaximum
public import MathlibExt.Probability.BrownianMotionExistence
public import MathlibExt.Probability.OrnsteinUhlenbeck

/-!
# The maximum of a Brownian motion: tests

* For `ε = 1/2` the algorithm has `⌈3 log₂ 2⌉ + 8 = 11` levels.
* With two levels and zero confidence widths, on a constant path the algorithm keeps every
  cell: it returns `0` after `2 + 1 + 2 = 5` queries. On the path `t ↦ t` it keeps only the
  right half at each level: it returns `1` after `2 + 1 + 1 = 4` queries.
* The theorem applies to a Brownian motion with measurable values and continuous paths, which
  exists.
-/

public section

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.BrownianMaximumTests

open MeasureTheory ProbabilityTheory Set Real Cslib Cslib.MachineLearning.OptimisticOptimization
open scoped NNReal ENNReal

-- For `ε = 1/2` the algorithm has `11` levels.
example : brownianLevels (1 / 2) = 11 := by
  rw [brownianLevels, one_div_one_div, Real.logb_self_eq_one (by norm_num), mul_one]
  norm_num

-- On a constant path, with two levels and zero widths: output `0` after `5` queries.
example (c : ℝ) : (levelAlgorithm (fun _ ↦ 0) 2).eval (pathOracle fun _ ↦ c) = 0 ∧
    (levelAlgorithm (fun _ ↦ 0) 2).countQueries (pathOracle fun _ ↦ c) = 5 := by
  constructor
  · simp [levelAlgorithm, levels, levelStep, queryAll, splitCells, updateBest, pathOracle]
  · simp [levelAlgorithm, levels, levelStep, queryAll, splitCells, updateBest, pathOracle]

-- On the path `t ↦ t`, with two levels and zero widths: output `1` after `4` queries.
example : (levelAlgorithm (fun _ ↦ 0) 2).eval (pathOracle fun t ↦ (t : ℝ)) = 1 ∧
    (levelAlgorithm (fun _ ↦ 0) 2).countQueries (pathOracle fun t ↦ (t : ℝ)) = 4 := by
  constructor
  · simp [levelAlgorithm, levels, levelStep, queryAll, splitCells, updateBest, pathOracle,
      cellMid]
    norm_num
    simp [queryAll, updateBest, pathOracle]
    norm_num
  · simp [levelAlgorithm, levels, levelStep, queryAll, splitCells, updateBest, pathOracle,
      cellMid]
    norm_num
    simp [queryAll]

-- The theorem applied to a Brownian motion that exists.
example (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (μ : Measure (ℝ≥0 → ℝ)) (W : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ), IsBrownianReal W μ ∧
      μ {ω | W ((brownianMaxAlgorithm ε).eval (pathOracle (W · ω))) ω <
        (⨆ s : Icc (0 : ℝ≥0) 1, W s ω) - ε} ≤ ENNReal.ofReal ε ∧
      ∫⁻ ω, ((brownianMaxAlgorithm ε).countQueries (pathOracle (W · ω)) : ℝ≥0∞) ∂μ ≤
        ENNReal.ofReal (100000 * Real.log (1 / ε) ^ 2) := by
  obtain ⟨μ, hB⟩ := exists_isPreBrownianReal_eval
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨W, hWm, hWc, -, hW⟩ :=
    hB.exists_isBrownianReal_modification fun t ↦ measurable_pi_apply t
  obtain ⟨-, h2, h3⟩ := brownianMaxAlgorithm_spec hW hWm hWc hε0 hε1
  exact ⟨μ, W, hW, h2, h3⟩

end CSLibExtTest.MachineLearning.OptimisticOptimization.BrownianMaximumTests

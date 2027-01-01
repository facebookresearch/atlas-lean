/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MarkovMultiplicativeSingleType

/-!
# Tests for the single-type stationary distribution and its moments

* A single-type process has a stationary law.
* With growth factor identically one and survival probability one half, every real-power moment
  of the stationary size is one.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Economics.MarkovMultiplicativeProcessWithResetWanted
open Domains.Economics.MarkovMultiplicativeSingleType

namespace DomainsTest.Economics.MarkovMultiplicativeSingleType

-- A single-type process with survival probability in `(0, 1)` has a stationary law.
example (d : ResetData 1) (hυ : d.survival 0 0 ∈ Set.Ioo 0 1) :
    ∃ μ : ProbabilityMeasure (State 1),
      IsStationaryLaw (markovMultiplicativeProcessWithReset 1 d).1.kernel μ :=
  (existsUnique_stationaryLaw_and_moment_eq d hυ).1.exists

-- With `G = 1` and `υ = 1/2` the stationary size is `1`, so every moment is `1`.
example (d : ResetData 1) (hυ : d.survival 0 0 = 1 / 2)
    (hG : (d.growth 0 0 : Measure Positive) = Measure.dirac resetSize)
    (μ : ProbabilityMeasure (State 1))
    (hμ : IsStationaryLaw (markovMultiplicativeProcessWithReset 1 d).1.kernel μ) (z : ℝ) :
    ∫⁻ x, ENNReal.ofReal (x.1.val ^ z) ∂(μ : Measure (State 1)) = 1 := by
  have hψ : moment d 0 0 z = 1 := by
    rw [moment, hG, lintegral_dirac]
    simp [resetSize]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) < 1 := ENNReal.ofReal_lt_one.2 (by norm_num)
  have hsub : (1 : ENNReal) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [(existsUnique_stationaryLaw_and_moment_eq d (by rw [hυ]; norm_num)).2 μ hμ z
    (by rw [hψ, hυ, mul_one]; exact hhalf), hψ, hυ, mul_one, hsub,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  exact ENNReal.div_self (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top

end DomainsTest.Economics.MarkovMultiplicativeSingleType

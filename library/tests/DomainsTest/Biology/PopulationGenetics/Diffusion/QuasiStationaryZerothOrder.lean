/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.Diffusion.QuasiStationaryZerothOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the zeroth-order subcritical quasi-stationary law

* For two types with weights `1/2` each, the Laplace transform of the exponential mixture at
  `φ = (1, 3)` is `1/4 + 1/8 = 3/8`.
* For one type, the mixture is the exponential law of mean `1` on the line, and its Laplace
  transform at `c > 0` is `1 / (1 + c)`.
-/

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.QuasiStationaryZerothOrder

open MeasureTheory
open WantedExt.Biology.PopulationGenetics.Diffusion.QuasiStationaryZerothOrderWanted
open MathlibExt.Probability.MultitypeFellerDiffusion (laplaceTest)

-- Two types with equal weights.
example : ∫ x, laplaceTest ![1, 3] x ∂(zerothOrderMixture ![1 / 2, 1 / 2]) = 3 / 8 := by
  rw [quasiStationaryLaplace_zerothOrder _ (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two]) _ (fun i => by fin_cases i <;> norm_num)]
  norm_num [Fin.sum_univ_two]

-- One type: the exponential law's Laplace transform.
example {c : ℝ} (hc : 0 < c) :
    ∫ x, laplaceTest ![c] x ∂(zerothOrderMixture ![1]) = 1 / (1 + c) := by
  rw [quasiStationaryLaplace_zerothOrder _ (fun i => by fin_cases i; norm_num) (by simp) _
    (fun i => by fin_cases i; simpa using hc)]
  simp

end DomainsTest.Biology.PopulationGenetics.Diffusion.QuasiStationaryZerothOrder

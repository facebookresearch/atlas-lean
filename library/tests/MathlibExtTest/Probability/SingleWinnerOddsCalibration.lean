/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SingleWinnerOddsCalibration
import Mathlib.Tactic

/-! # Exact calibration of single-winner sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent sampling, p. 24; §2.3.3, Algorithm 2.35, pp. 29–30. Vadhan uses independent sampling and weighted selection of clauses. The singleton-round mechanism and its best odds scale are proved here. -/

open MathlibExt.Probability.SingleWinnerOddsCalibration
namespace SingleWinnerOddsCalibrationTest
-- Two unit odds at scale one give one-quarter probability to each singleton.
example : sole (fun _ : Bool ↦ 1) 1 false=1/4 := by
  have e : Finset.univ.erase false={true} := by decide
  norm_num [sole,e]
end SingleWinnerOddsCalibrationTest

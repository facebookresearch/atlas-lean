/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OpposedCyclicWinnerExposure
import Mathlib.Tactic

/-! # Opposite scans of an active directory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, p. 67. Vadhan motivates fast lookup in a stored directory. In this experiment an active entry is returned according to a random cyclic starting priority. -/

namespace OpposedCyclicWinnerExposureTest
open MathlibExt.Probability.OpposedCyclicWinnerExposure

example : balances (!·) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 2) ∧
    ¬balances (!·) (fun _ ↦ 1) (fun _ ↦ 1) (fun b ↦ if b then 2 else 3) := by
  norm_num [balances,Bool.forall_bool]

end OpposedCyclicWinnerExposureTest

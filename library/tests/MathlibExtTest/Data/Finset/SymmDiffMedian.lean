/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Finset.SymmDiffMedian
import Mathlib.Data.Fintype.Fin

private def tied : Bool → Finset (Fin 3)
  | false => {0, 1}
  | true => {1, 2}

example : Finset.strictMajority tied = {1} := by decide

example : Finset.symmDiffScore tied {1} = 2 ∧ Finset.symmDiffScore tied {0, 1, 2} = 2 := by decide

example : ∀ T, Finset.symmDiffScore tied {0, 1, 2} ≤ Finset.symmDiffScore tied T :=
  (Finset.symmDiffScore_minimal_iff _ _).2 (by decide)

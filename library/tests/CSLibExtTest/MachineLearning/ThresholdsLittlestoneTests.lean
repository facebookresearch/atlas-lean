/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ThresholdsLittlestone
import Mathlib.Tactic

/-!
# Tests for the thresholds

* On $8$ points the thresholds have Littlestone dimension $3$.
* The thresholds on $\mathbb{R}$ have VC dimension $1$.
* The thresholds on $[0, 1]$ have infinite Littlestone dimension but VC dimension $1$.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.ThresholdsLittlestone

open Cslib.MachineLearning.PACLearning Cslib.MachineLearning.Littlestone
  CSLibExt.MachineLearning.ThresholdsLittlestone
open scoped unitInterval

/-- On $8$ points the thresholds have Littlestone dimension $3$. -/
example : littlestoneDimension (thresholds (fun k : Fin (2 ^ 3) => (k : ℝ)) Set.univ) = 3 :=
  littlestoneDimension_thresholds_fin (by norm_num)

/-- The thresholds on $\mathbb{R}$ have VC dimension $1$. -/
example : vcDim (thresholds id Set.univ) = 1 := vcDim_thresholds_real.2

/-- The thresholds on $[0, 1]$ have infinite Littlestone dimension but VC dimension $1$. -/
example : littlestoneDimension (thresholds (fun x : I => (x : ℝ)) (Set.Icc 0 1)) = ⊤ ∧
    vcDim (thresholds (fun x : I => (x : ℝ)) (Set.Icc 0 1)) = 1 :=
  ⟨littlestoneDimension_thresholds_unitInterval, vcDim_thresholds_unitInterval.2⟩

end CSLibExtTest.MachineLearning.ThresholdsLittlestone

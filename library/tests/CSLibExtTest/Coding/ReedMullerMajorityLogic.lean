/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.ReedMullerMajorityLogic

open Cslib.CodingTheory.ReedMuller

-- The constant-one repetition word with an error at the origin.
example : majorityLogicDecode 0 (fun X : Finset (Fin 2) ↦ if X = ∅ then 0 else 1) ∅ = 1 := by
  decide

-- Correct one error on the affine polynomial 1 + X₀. Recovering its constant
-- coefficient requires removing the linear part before voting in degree zero.
private def noisyAffine (X : Finset (Fin 3)) : ZMod 2 :=
  (if 0 ∈ X then 0 else 1) + (if X = ∅ then 1 else 0)

example : majorityLogicDecode 1 noisyAffine {0} = 1 ∧ majorityLogicDecode 1 noisyAffine ∅ = 1 ∧
    majorityLogicDecode 1 noisyAffine {1} = 0 := by decide

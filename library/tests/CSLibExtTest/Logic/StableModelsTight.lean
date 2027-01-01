/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.StableModelsTight

/-!
# Tests for stable models of tight programs

* A supported model of a tight program is stable.
* The program `p ← p` is not tight.
-/

open Cslib.LogicProgramming Cslib.LogicProgramming.NormalProgram
open MetaMathlibExt.Complexity.NPComplete.StableModelExistence
open MathlibExt.Logic.SupportedModelsWanted

namespace CSLibExtTest.Logic.StableModelsTight

-- A supported model of a tight program is a stable model.
example (P : NormalProgram ℕ) (hP : (Wanted.tightness ℕ).1 P) (M : Finset ℕ)
    (hM : IsSupportedModel P (M : Set ℕ)) : IsStableModel P.toStableModelInstance M :=
  (isStableModel_iff_isSupportedModel_of_tight.1 P hP M).2 hM

-- The one-rule program `3 ← 3` is not tight, and `{3}` is a supported model that is not stable.
example : ¬(Wanted.tightness ℕ).1 {GroundRule.ofLists 3 [3] []} ∧
    IsSupportedModel ({GroundRule.ofLists 3 [3] []} : NormalProgram ℕ) {3} ∧
    ¬IsStableModel ({GroundRule.ofLists 3 [3] []} : NormalProgram ℕ).toStableModelInstance {3} :=
  isStableModel_iff_isSupportedModel_of_tight.2 3

end CSLibExtTest.Logic.StableModelsTight

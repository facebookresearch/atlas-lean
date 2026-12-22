/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LogicProgramming.NormalProgram.StableModelInstance

namespace StableModelInstanceTest

open Cslib.LogicProgramming MetaMathlibExt.Complexity.NPComplete.StableModelExistence

/-- The instance lists the rules of the program, each as head, positive body and negative body. -/
example (P : NormalProgram ℕ) :
    P.toStableModelInstance = P.toList.map fun r => (r.head, r.pos.toList, r.neg.toList) :=
  rfl

/-- The instance has one entry per rule. -/
example (P : NormalProgram ℕ) : P.toStableModelInstance.length = P.toList.length := by
  simp [NormalProgram.toStableModelInstance]

end StableModelInstanceTest

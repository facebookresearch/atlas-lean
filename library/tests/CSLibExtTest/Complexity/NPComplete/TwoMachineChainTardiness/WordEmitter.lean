/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineChainTardiness.WordEmitter

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

open MetaMathlibExt BitstringEncoding ComplexityTheory

example : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ u, F (bitEncode u) = bitEncode (Emit.build u) := Emit.raw_build

example : (Emit.graph ([true], 5, [], 10, 0)).k = 1 := by decide

example : Emit.build ([false, true], 1, [], 2, 0) = (0, [], [], [], 0) := by
  simp [Emit.build, Emit.graph]

example : (Emit.build ([], 0, [], 0, 0)).2.2.2.2 = 0 := by decide

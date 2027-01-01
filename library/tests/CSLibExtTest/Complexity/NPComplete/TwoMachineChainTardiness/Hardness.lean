/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineChainTardiness.Hardness

open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

open MetaMathlibExt ComplexityTheory BitstringEncoding

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.satDec x = multiprocessorTaskOpenShopChainsTardinessDec (f x) :=
  satDec_polyManyOneRed_multiprocessorTaskOpenShopChainsTardiness

example : multiprocessorTaskOpenShopChainsTardinessDec [] = false := rfl

example : multiprocessorTaskOpenShopChainsTardinessDec
    (bitEncode (Emit.build ([false], 0, [], 1, 0))) = false := by
  have h : Emit.build ([false], 0, [], 1, 0) = (0, [], [], [], 0) := by
    simp [Emit.build, Emit.graph]
  simp [h, multiprocessorTaskOpenShopChainsTardinessDec, bitDecode_bitEncode, WellFormed]

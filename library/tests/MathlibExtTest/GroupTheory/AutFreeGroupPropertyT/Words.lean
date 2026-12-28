/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AutFreeGroupPropertyT.Words

/-! Tests for the kernel arithmetic with words: free cancellation, and the checks of substitutions on
correct and on wrong input. -/

namespace MathlibExtTest.GroupTheory.AutFreeGroupPropertyT.Words

open MathlibExt.GroupTheory.AutFreeGroupPropertyT

-- The digit `2` is the first generator, `3` its inverse, and `4` the second generator.
private def exchange (d : ℕ) : ℕ := [0, 0, 4, 5, 2, 3].getD d d

private def multiply (d : ℕ) : ℕ := [0, 0, 0x42, 0x35].getD d d

private def multiplyInv (d : ℕ) : ℕ := [0, 0, 0x52, 0x34].getD d d

private def collapse (d : ℕ) : ℕ := [0, 0, 2, 3, 2, 3].getD d d

-- In a reversed word the lowest digit is the last letter; it cancels against its inverse only.
example : push 0x42 3 = 4 ∧ push 0x42 5 = 0x425 := by decide +kernel

-- The exchange of two generators is an involution made of single letters.
example : okPair exchange exchange = true ∧ chkL [exchange] = true := by decide +kernel

-- Multiplying a generator is invertible, with the given inverse only, and is no signed permutation.
example : okPair multiply multiplyInv = true ∧ okPair multiply multiply = false ∧
    chkL [multiply] = false ∧ chkL [multiply, multiplyInv] = true := by decide +kernel

-- Sending two generators to one is rejected.
example : okPair collapse collapse = false := by decide +kernel

end MathlibExtTest.GroupTheory.AutFreeGroupPropertyT.Words

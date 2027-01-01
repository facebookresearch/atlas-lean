/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.Contraction

/-! The three steps of the section quotient cycle starting at `b`. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter

example : turn (gen b) = gen c * gen a := by simp [turn, part]
example : turn (gen c * gen a) = gen d * gen a := by simp [turn, part]
example : turn (gen d * gen a) = gen b := by simp [turn, part]
example : atVertex (gen b) [true, true, true] = gen b := by simp [atVertex, part]

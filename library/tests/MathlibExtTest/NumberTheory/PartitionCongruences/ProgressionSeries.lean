/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.ProgressionSeries

/-!
# Shifts and the first partition number extracted at five
-/

open PowerSeries MathlibExt.PartitionCongruences MetaMathlibExt

example : displacement 5 1 = 1 ∧ displacement 5 2 = 1 ∧ displacement 7 3 = 100 ∧
    displacement 11 4 = 610 := by decide

example : coeff 1 (progression 5 1) = (partitionFunction 4 : ℂ) := by
  rw [progression, coeff_mk, ite_eq_left (by decide)]
  rfl

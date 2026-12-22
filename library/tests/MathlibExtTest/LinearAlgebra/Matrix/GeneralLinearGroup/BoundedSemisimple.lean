/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.BoundedSemisimple

open Matrix Matrix.GeneralLinearGroup

#check @exists_card_le_of_satisfiesFewCharpolys

-- The trivial subgroup satisfies `C(0, 1)`, with `H = {1}`.
example : SatisfiesFewCharpolys (ℓ := 3) 0 1 ⊥ := by
  classical
  refine ⟨{1}, fun h hh => by simp_all, ?_, ?_⟩
  · simp
  · simp

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ModelTheory.MetricExistsForallUndecidable

open Cslib.Decidability Cslib.Logic.MetricExistsForall

example : ¬TM2Decidable (· ∈ ValidCodes {integerLine}) :=
  not_tm2Decidable_validCodes_of_integerLine_mem _ (Set.mem_singleton _)

private def realLine : Space where
  carrier := ℝ
  metric := inferInstance
  nonempty := inferInstance

example : ¬ComputablePred (· ∈ ValidCodes {integerLine, realLine}) := by
  rw [← tm2Decidable_iff_computablePred]
  exact not_tm2Decidable_validCodes_of_integerLine_mem _ (Set.mem_insert _ _)

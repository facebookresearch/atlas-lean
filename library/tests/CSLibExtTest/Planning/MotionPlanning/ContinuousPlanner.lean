/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.MotionPlanning.ContinuousPlanner

/-! # Regression tests for continuous motion planners -/

namespace CSLibExtTest.Planning.MotionPlanning.ContinuousPlanner

open Cslib.Planning.MotionPlanning

-- A singleton admits a continuous planner.
example : HasContinuousMotionPlanner Unit :=
  (hasContinuousMotionPlanner_iff_contractible Unit).mpr inferInstance

-- The empty space has the vacuous planner, but is not contractible.
example : HasContinuousMotionPlanner Empty := by
  refine ⟨⟨fun p => Empty.elim p.1, ?_⟩, fun a => a.elim⟩
  exact continuous_iff_continuousAt.mpr fun p => p.1.elim

example : ¬ ContractibleSpace Empty := by
  intro h
  obtain ⟨e⟩ := h.hequiv_unit'
  exact (e.invFun ()).elim

end CSLibExtTest.Planning.MotionPlanning.ContinuousPlanner

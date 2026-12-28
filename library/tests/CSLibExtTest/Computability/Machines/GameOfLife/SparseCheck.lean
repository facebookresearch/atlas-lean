/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.GameOfLife.SparseCheck

/-!
# A finite symbolic certificate for a whole-plane update

An isolated cell reads an arbitrary stream age. Whether that bit is live or dead,
its next whole-plane state is empty. The finite checker establishes the result,
including all sites outside the finite influence list.
-/

open Cslib.Computability.GameOfLife Cslib.Computability.GameOfLife.Symbolic

private def isolated : Sparse := .node (fun _ => 0) (.var (0, 5)) .empty .empty

private theorem checked : isolated.checkStep .empty = true := by decide

example (env : Environment) : step (isolated.lookup.state env) = ∅ := by
  rw [Sparse.step_of_checkStep checked env]
  exact Sparse.empty_state env

#print axioms checked
#print axioms Sparse.influence_state_subset
#print axioms Sparse.influence_subset_of_checkInfluence
#print axioms Sparse.step_of_checkStep

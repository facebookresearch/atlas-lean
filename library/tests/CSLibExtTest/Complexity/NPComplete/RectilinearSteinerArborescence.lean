/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence
import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Bridge

open MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence
open MetaMathlibExt.ComplexityTheory

example : rectilinearSteinerArborescenceDec ∈ NP :=
  rectilinearSteinerArborescence_npComplete.1

example (L : DecisionProblem) (hL : L ∈ NP) :
    Cslib.CookLevin.PolyManyOneRed L rectilinearSteinerArborescenceDec :=
  rectilinearSteinerArborescence_npComplete.2 L hL

-- The same two-edge tree costs exactly two, regardless of the order of its edges.
example : Witness.check (([(1, 1)], 2), [((1, 0), (1, 1)), ((0, 0), (1, 0))]) = true := by
  decide

example : Witness.check (([(1, 1)], 1), [((0, 0), (1, 0)), ((1, 0), (1, 1))]) = false := by
  decide

-- An exposed vertical wire cannot be part of a closed sheet.
example : Emit.check ([], [[Logic.straight] ++ List.replicate 6 Logic.blank]) = false := by
  decide +kernel

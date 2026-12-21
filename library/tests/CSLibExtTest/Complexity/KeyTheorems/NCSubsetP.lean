/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.NCSubsetP

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

example : circuitEval [.var 0, .var 1, .notGate 0, .andGate [1, 2], .orGate [0, 3]]
    (fun i : Fin 2 => i == 1) = [false, true, true, true, true] := by decide

open MetaMathlibExt.Complexity.KeyTheorems.NCSubsetP

example (k : ℕ) : NCK k ⊆ P :=
  (Set.subset_iUnion NCK k).trans nc_subset_p

example {L : DecisionProblem} (h : L ∈ NC) :
    IsPolyTime L := nc_subset_p h

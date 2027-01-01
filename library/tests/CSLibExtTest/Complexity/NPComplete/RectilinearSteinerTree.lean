/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree

open MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree
open Cslib.Complexity.DenseSAT

-- A dangling bit leaves the empty formula, whereas an empty clause is unsatisfiable.
example : rectilinearSteinerTreeDec (reduceDense [true]) = true := by
  rw [← reduceDense_correct]
  simp only [denseSatDec, decide_eq_true_eq]
  exact ⟨[], by simp [cnfSat, decodeCNF, decodeAux]⟩

example : rectilinearSteinerTreeDec (reduceDense [false, false]) = false := by
  rw [← reduceDense_correct]
  simp [denseSatDec, SAT, cnfSat, clauseSat, decodeCNF, decodeAux]

example : Cslib.Complexity.NPComplete rectilinearSteinerTreeDec :=
  rectilinearSteinerTree_npComplete

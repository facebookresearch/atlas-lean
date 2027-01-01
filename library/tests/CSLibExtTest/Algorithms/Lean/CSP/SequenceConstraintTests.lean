/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.CSP.SequenceConstraint
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for SEQUENCE row differencing

Two equal positive columns give parallel arcs. The negative singleton in the last row
gives an arc with its tail in the extra row.
-/

open Matrix MathlibExt.Combinatorics.Graph

namespace Cslib.Algorithms.Lean.SequenceConstraint

private def blocks : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 0; 1, 1, -1]

example : rowDifference blocks = -ArcNetwork.incidenceMatrix
    (![0, 0, 2] : Fin 3 → Fin 3) ![2, 2, 1] := by
  ext i j
  simp only [rowDifference, of_apply, paddedDiff, Pi.sub_apply]
  cases i using Fin.cases with
  | zero => fin_cases j <;> norm_num [blocks, ArcNetwork.incidenceMatrix]
  | succ i =>
    rw [Fin.cons_succ]
    fin_cases i <;> fin_cases j <;> norm_num [blocks, Fin.snoc, ArcNetwork.incidenceMatrix]

example : paddedDiff ![(5 : ℝ), 1] = ![5, -4, -1] := by
  funext i
  fin_cases i <;> norm_num [paddedDiff, Fin.snoc, Fin.cons]

example :
    let x : Fin 3 → ℤ := ![2, 3, 4]
    rowDifference blocks *ᵥ (fun j => (x j : ℝ)) = paddedDiff ![5, 1] := by
  have h := row_differencing blocks ![5, 1] ![0, 0, 1] (fun _ => 1) ![1, 1, -1]
    (by decide) (by intro j; fin_cases j <;> simp)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [blocks])
  apply (h.2.1 ![2, 3, 4]).mpr
  funext i
  fin_cases i <;> norm_num [blocks, mulVec, dotProduct, Fin.sum_univ_succ]

end Cslib.Algorithms.Lean.SequenceConstraint

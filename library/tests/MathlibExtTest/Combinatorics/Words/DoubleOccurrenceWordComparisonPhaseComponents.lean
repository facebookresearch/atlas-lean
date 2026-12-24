/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.DoubleOccurrenceWordComparisonPhaseComponents
public meta import MathlibExt.Combinatorics.Words.DoubleOccurrenceWordComparisonPhaseComponents

import Mathlib.Tactic
open DoublePhase

example : reading (fun i j : Fin 2 => decide (i < j)) (fun i j => decide (j < i)) 0 1 = 2 := by
  decide

private def first (i : Fin 4) := i.val
private def second (i : Fin 4) := (![1,0,3,2] : Fin 4 → ℕ) i
private def mixedA (i : Fin 4) := (![1,0,2,3] : Fin 4 → ℕ) i
private def mixedB (i : Fin 4) := (![0,1,3,2] : Fin 4 → ℕ) i
private def before (p : Fin 4 → ℕ) (i j : Fin 4) := decide (p i < p j)
example : ∀ i j, reading (before first) (before second) i j =
    reading (before mixedA) (before mixedB) i j := by decide

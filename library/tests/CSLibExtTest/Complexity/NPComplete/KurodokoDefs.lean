/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KurodokoDefs
-- Decidability of connectivity on finite graphs, used to check the connection rule.
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Tests for the KURODOKO definitions

On small boards the rules are decided by running through every set of black squares.
-/

namespace CSLibExtTest.Complexity.NPComplete.KurodokoDefs

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Kurodoko

/-! ### Lines of sight -/

-- A white square sees itself and the white squares before the first black one.
example : Visible (∅ : Finset (Fin 1 × Fin 3)) (0, 0) (0, 2) := by decide
example : Visible ({(0, 1)} : Finset (Fin 1 × Fin 3)) (0, 0) (0, 0) := by decide
example : ¬Visible ({(0, 1)} : Finset (Fin 1 × Fin 3)) (0, 0) (0, 1) := by decide
example : ¬Visible ({(0, 1)} : Finset (Fin 1 × Fin 3)) (0, 0) (0, 2) := by decide

-- There is no diagonal line of sight.
example : ¬Visible (∅ : Finset (Fin 2 × Fin 2)) (0, 0) (1, 1) := by decide

/-! ### Well-formed instances -/

local instance instDecidablePredWellFormed : DecidablePred WellFormed := fun _ => by
  unfold WellFormed; infer_instance

-- A clue is at a row below `h` and a column below `w`.
example : WellFormed (3, 1, [((0, 2), 2)]) := by decide
example : ¬WellFormed (3, 1, [((2, 0), 2)]) := by decide

-- Its value is between `1` and `w + h - 1`.
example : WellFormed (3, 1, [((0, 0), 3)]) := by decide
example : ¬WellFormed (3, 1, [((0, 0), 4)]) := by decide
example : ¬WellFormed (3, 1, [((0, 0), 0)]) := by decide

-- A square carries at most one clue, and the board is not empty.
example : ¬WellFormed (3, 1, [((0, 0), 2), ((0, 0), 2)]) := by decide
example : ¬WellFormed (0, 1, []) := by decide

/-! ### Feasible instances -/

local instance instDecidableRelGridAdj (i : KurodokoInstance) : DecidableRel (Grid i).Adj :=
  fun _ _ => decidable_of_iff' _ SimpleGraph.boxProd_adj

local instance instDecidablePredPreconnected (i : KurodokoInstance) :
    DecidablePred fun B : Finset (Fin i.2.1 × Fin i.1) =>
      ((Grid i).induce {v | v ∉ B}).Preconnected := fun _ => inferInstance

local instance instDecidablePredKurodokoFeasible : DecidablePred KurodokoFeasible := fun _ => by
  unfold KurodokoFeasible; infer_instance

-- One black square cuts a row of three. A black square next to the clue would leave the last
-- square of the row, which cannot be black too, cut off from the clue.
example : KurodokoFeasible (3, 1, [((0, 0), 2)]) := by decide
example : ¬KurodokoFeasible (3, 1, [((0, 0), 1)]) := by decide

-- The same happens around a corner of a `2 × 2` board.
example : KurodokoFeasible (2, 2, [((0, 0), 2)]) := by decide +kernel
example : ¬KurodokoFeasible (2, 2, [((0, 0), 1)]) := by decide +kernel

-- The square itself is counted once: the middle of a `3 × 3` board sees at most five squares.
example : KurodokoFeasible (3, 3, [((1, 1), 5)]) := by decide +kernel

/-! ### The decision problem -/

private theorem dec_iff (i : KurodokoInstance) :
    kurodokoDec (bitEncode i) = true ↔ WellFormed i ∧ KurodokoFeasible i := by
  simp [kurodokoDec]

example : kurodokoDec (bitEncode ((3, 1, [((0, 0), 2)]) : KurodokoInstance)) = true :=
  (dec_iff _).mpr (by decide)

example : kurodokoDec (bitEncode ((3, 1, [((0, 0), 1)]) : KurodokoInstance)) = false :=
  Bool.eq_false_iff.mpr (mt (dec_iff _).mp (by decide))

-- Malformed and undecodable inputs are rejected.
example : kurodokoDec (bitEncode ((3, 1, [((2, 0), 2)]) : KurodokoInstance)) = false :=
  Bool.eq_false_iff.mpr (mt (dec_iff _).mp (by decide))

example : kurodokoDec [] = false := by
  have h : bitDecode (α := KurodokoInstance) [] = none := rfl
  simp [kurodokoDec, h]

end CSLibExtTest.Complexity.NPComplete.KurodokoDefs

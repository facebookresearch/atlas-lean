/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardinessHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to TWO PARALLEL MACHINES, UNIT CHAINS, TOTAL TARDINESS: tests

Every edge `(u, v)` gives three edge labels `(u, v, c)`, one for each color `c`, and two vertex
labels, one for each end. A label has three rows: `(v, v, 0)`, `(v, v, 1)` and `(v, v, 2)` for the
vertex label of `v`, and `(u, u, c)`, `(v, v, c)` and `(u, v, c)` for the edge label `(u, v, c)`.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardinessHardness

open MetaMathlibExt.Complexity.NPComplete TwoProcessorUnitChainsTotalTardiness
open Cslib.Complexity

-- The labels of one edge: first the edge labels, then the vertex labels of its ends.
example : labels [(0, 1)] = [(0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 0, 0), (1, 1, 0)] := by
  decide +kernel

-- The rows of an edge label and of a vertex label.
example : (List.range 3).map (row (0, 1, 2)) = [(0, 0, 2), (1, 1, 2), (0, 1, 2)] := by
  decide +kernel

example : (List.range 3).map (row (1, 1, 0)) = [(1, 1, 0), (1, 1, 1), (1, 1, 2)] := by
  decide +kernel

-- With one label: 13 slots, one clock job per slot, one wall job due at time 5, and three blocks
-- of two pieces due at the end followed by two pieces due at time 0: 26 jobs on two machines.
example : horizon 1 = 13 ∧ gap 1 1 = 5 := by decide +kernel

example : (jobsOf [(0, 0, 0)]).length = 2 * horizon 1 := by decide +kernel

-- The cost bound for one label.
example : budget 1 = 49 := by decide +kernel

-- SAT reduces to the problem, so it is NP-hard.
example : NPHard twoProcessorUnitChainsTotalTardinessDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_twoProcessorUnitChainsTotalTardiness

end CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardinessHardness

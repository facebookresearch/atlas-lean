/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphsMemNP
import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeMemNP

/-! # Tests for sparse co-trapezoid and domination certificates -/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs

open BitstringEncoding DominatingSetGirthNineHX85K14Free

example : dominatingSetCoTrapezoidGraphsDec ∈ Cslib.Complexity.NP :=
  dominatingSetCoTrapezoidGraphs_mem_NP

-- One omitted vertex and two rows, even with exponentially many isolated vertices.
example : dominatingSetCoTrapezoidGraphsDec
    (bitEncode ((2 ^ 40, [(1, 0)], 2 ^ 40 - 1) : DominatingSet.DominatingSetInstance)) = true := by
  simp only [dominatingSetCoTrapezoidGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  apply sound (w := ([(0, 1)], [(0, (0, 0), 0, 0), (1, (1, 1), 1, 1)]))
  simp [Accept, Drawing, Apart, Covers, Link, DominatingSet.WellFormed]

-- Crossing segments meet, even though the projections on both lines are disjoint.
example : Drawing [] [(0, (0, 0), 1, 1), (1, (1, 1), 0, 0)] := by
  unfold Drawing Apart Link
  decide

-- A common endpoint on just one line already precludes an edge in the input graph.
example : ¬ Drawing [(0, 1)] [(0, (0, 1), 0, 0), (1, (1, 2), 1, 1)] := by
  unfold Drawing Apart Link
  decide

-- Every edge endpoint needs a row, and an unlisted edge must not be introduced.
example : ¬ Drawing [(0, 1)] [(0, (0, 0), 0, 0)] := by
  unfold Drawing Apart Link
  decide

example : ¬ Drawing [] [(0, (0, 0), 0, 0), (1, (1, 1), 1, 1)] := by
  unfold Drawing Apart Link
  decide

end MetaMathlibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs

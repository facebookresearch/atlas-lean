/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardinessHardness
import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to NO-WAIT OPEN SHOP `O2|p_ij=1;chains;no-wait|ΣT_i`: tests

An instance of `P2|chains;p_i=1|ΣT_i` lists its jobs as triples `(1, 1, d)`, the bound, and all
pairs of its order. Its shop lists the doubled due dates, the arcs between neighbors in a chain, and
the doubled bound. If the jobs are not unit jobs of weight `1`, or the pairs are not a strict order
on them, the shop also has an arc from job `0` to itself.
-/

namespace CSLibExtTest.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardinessHardness

open MetaMathlibExt.Complexity.NPComplete O2UnitChainsNoWaitTotalTardiness
open Cslib.Complexity

-- The chain `0 → 1 → 2`, listed with the pair `(0, 2)`, has two arcs.
example : direct 3 [(0, 2), (0, 1), (1, 2)] = [(0, 1), (1, 2)] := by decide

-- A pair listed twice gives one arc, and different chains do not interact.
example : direct 4 [(2, 0), (1, 3), (2, 0)] = [(1, 3), (2, 0)] := by decide

-- A chain `0 → 1` and a job on its own, with due dates `0`, `3`, `2` and the bound `4`.
example : shop (([(1, 1, 0), (1, 1, 3), (1, 1, 2)], 4), [(0, 1)]) = ([0, 6, 4], [(0, 1)], 8) := by
  decide

-- The empty instance.
example : shop (([], 0), []) = ([], [], 0) := by decide

-- A job of length `2`, a job of weight `0`, a pair that names a missing job, a pair of a job with
-- itself, and the pairs `(0, 1)` and `(1, 2)` without `(0, 2)`.
example : loops (([(2, 1, 1)], 0), []) = [(0, 0)] := by decide

example : loops (([(1, 0, 1)], 0), []) = [(0, 0)] := by decide

example : loops (([(1, 1, 1)], 0), [(0, 1)]) = [(0, 0)] := by decide

example : loops (([(1, 1, 1)], 0), [(0, 0)]) = [(0, 0)] := by decide

example : loops (([(1, 1, 1), (1, 1, 1), (1, 1, 1)], 0), [(0, 1), (1, 2)]) = [(0, 0)] := by decide

-- A strict order that is not chain-like has no such arc. Its shop keeps both arcs of the job with
-- two successors, so it is not well formed either.
example : shop (([(1, 1, 1), (1, 1, 1), (1, 1, 1)], 0), [(0, 1), (0, 2)]) =
    ([2, 2, 2], [(0, 1), (0, 2)], 0) := by decide

example : ¬ F3UnitChainsLateJobs.WellFormed ([2, 2, 2], [(0, 1), (0, 2)], 0) := fun h =>
  absurd (h.2.2.1 (0, 1) (by decide) (0, 2) (by decide) rfl) (by decide)

-- With membership in NP, the reduction gives NP-completeness.
example : NPComplete o2UnitChainsNoWaitTotalTardinessDec :=
  .mk o2UnitChainsNoWaitTotalTardiness_mem_NP (NPHard.of_polyManyOneRed
    CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_o2UnitChainsNoWaitTotalTardiness)

end CSLibExtTest.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardinessHardness

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespanMemNP

/-!
# Certificates for multipurpose scheduling on two machines

Test a chain with a redundant arc, a missing entry of the reachability table, a fork,
and the empty schedule. In particular, two outgoing arcs need not mean two immediate successors.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespan

private abbrev chain : Edges := [(0, 1), (1, 2)]
private abbrev closure : Edges := [(0, 1), (1, 2), (0, 2)]
private abbrev jobs : Inst := ((2, [[(1, [1])], [(2, [2])], [(1, [1, 2])]], 4), closure)
private abbrev witness : Cert := (3, [0, 1, 2], [(1, 0, 1), (2, 1, 3), (1, 3, 4)], closure)

example : WellFormed jobs ∧ MultipurposeParallelTwoMachinesChainsMakespanFeasible jobs := by
  apply sound (c := witness)
  simp [check, indices, localOk, pairOk, tableOk, cover, closure, row]

example : ¬ tableOk [0, 1, 2] chain chain := by
  intro h
  have he := (h.1 0 (by decide) 2 (by decide)).mpr
    (.inr ⟨1, by decide, by decide, by decide⟩)
  exact absurd he (by decide)

example : ¬ tableOk [0, 1, 2] [(0, 1), (0, 2)] [(0, 1), (0, 2)] := by
  intro h
  have branch := (h.2 0 (by decide) 1 (by decide) 2 (by decide)).1
  simp [cover] at branch

example : check ((2, [], 0), []) (0, [], [], []) := by
  simp [check, indices, tableOk]

example : multipurposeParallelTwoMachinesChainsMakespanDec ∈ Cslib.Complexity.NP :=
  multipurposeParallelTwoMachinesChainsMakespan_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespan

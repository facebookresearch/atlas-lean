/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobsMemNP

/-! # Boundary cases for the open-shop certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobs

open BitstringEncoding

example : mpmOpenShopTwoMachinesUnitChainsLateJobsDec ∈ Cslib.Complexity.NP :=
  mpmOpenShopTwoMachinesUnitChainsLateJobs_mem_NP

-- A job finishing exactly on its due date need not be listed as late.
example : accepts (([[0]], [1], [], 0), 1, [0], [], [[0]], [[0]]) := by
  simp [accepts, shape, stages, arcs, operations, each, cell, List.range_succ]

-- Omitting a late job is not allowed, even with a spare unit of the budget.
example : ¬ accepts (([[0]], [0], [], 1), 1, [0], [], [[0]], [[0]]) := by
  simp [accepts, shape, stages, arcs, operations, each, cell, List.range_succ]

example : accepts (([[0]], [0], [], 1), 1, [0], [0], [[0]], [[0]]) := by
  simp [accepts, shape, stages, arcs, operations, each, cell, List.range_succ]

-- Repeating an index cannot hide a collision on the second job.
example : ¬ shape ([[0]], [1, 1], [], 0) (2, [0, 0], [], [[0], [0]], [[0], [0]]) := by
  simp [shape, List.range_succ]

-- The two jobs can run simultaneously on distinct machines, unless linked by precedence.
example : operations ([[0, 1]], [1, 1], [], 0) [0, 1] [] [[0], [0]] [[0], [1]] := by
  simp [operations, each, cell]

example : ¬ operations ([[0, 1]], [1, 1], [(0, 1)], 0) [0, 1] [] [[0], [0]] [[0], [1]] := by
  simp [operations, each, cell]

-- Duplicate arcs and duplicate machine sets are detected by position, not by value.
example : ¬ arcs [0, 1] [1, 2] [(0, 1), (0, 1)] := by
  simp [arcs, each]

example : ¬ stages [0, 1] [[0, 1], [1, 0, 1]] := by
  simp [stages, each]

example (x : List Bool) : verify (x, [true]) = false := by
  have h : bitDecode (α := Cert) [true] = none := by decide
  simp [verify, h]

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobs

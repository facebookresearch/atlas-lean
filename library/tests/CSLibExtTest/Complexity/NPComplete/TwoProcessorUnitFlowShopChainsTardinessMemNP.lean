/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessMemNP

/-!
# TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL TARDINESS WITH CHAINS belongs to NP: tests

The check on three jobs `0, 1, 2` due at `1, 3, 4`. With the chain `0 → 2` and the bound `K = 1`,
it accepts the schedule that starts job `j` at `j` on `M₁` and at `j + 1` on `M₂`, and it rejects
the same certificate with two jobs starting together on `M₁`. With `K = 0`, it rejects that
schedule. With `K = 2`, it rejects a schedule that starts job `2` on `M₁` before job `0` completes
on `M₂`, and accepts that schedule without the arc. It rejects two arcs into one job even when the
schedule respects both. Without arcs, it rejects two jobs starting together on `M₁` when only that
check fails.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessMemNP

open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardiness

-- Jobs `0, 1, 2` due at `1, 3, 4`, with the arcs `arcs` and the bound `K`.
private abbrev dueOneThreeFour (arcs : List (ℕ × ℕ)) (K : ℕ) :
    TwoProcessorUnitFlowShopChainsTardinessInstance :=
  ([1, 3, 4], arcs, K)

-- Job `j` starts at `j` on `M₁` and at `j + 1` on `M₂`, so only job `0`, due at `1` and complete
-- at `2`, is late, by one unit.
private abbrev staircase : List ℕ × List ℕ := ([0, 1, 2], [1, 2, 3])

-- The staircase passes with the chain `0 → 2` and `K = 1`; starting jobs `0` and `1` both at `0`
-- on `M₁` fails.
example : check (dueOneThreeFour [(0, 2)] 1, staircase) = true ∧
    check (dueOneThreeFour [(0, 2)] 1, [0, 0, 2], [1, 2, 3]) = false := by
  decide

-- The accepted staircase gives a well-formed instance with a schedule meeting the bound.
example : WellFormed (dueOneThreeFour [(0, 2)] 1) ∧
    TwoProcessorUnitFlowShopChainsTardinessFeasible (dueOneThreeFour [(0, 2)] 1) :=
  check_sound _ staircase (by decide)

-- With `K = 0` the staircase fails: its total tardiness is `1`.
example : check (dueOneThreeFour [(0, 2)] 0, staircase) = false := by
  decide

-- Job `2` starts at `1` on `M₁`, while job `0` runs on `M₂` from `1` to `2`; jobs `0` and `1` are
-- one unit late each. Only the arc fails.
private abbrev early : List ℕ × List ℕ := ([0, 2, 1], [1, 3, 2])

-- `early` fails with the arc and passes without it. The arcs `(0, 2)` and `(1, 2)` both end at job
-- `2`: a schedule that respects both, with jobs `0` and `2` one unit late, fails, since the
-- instance is malformed.
example : check (dueOneThreeFour [(0, 2)] 2, early) = false ∧
    check (dueOneThreeFour [] 2, early) = true ∧
    check (dueOneThreeFour [(0, 2), (1, 2)] 2, [0, 1, 3], [1, 2, 4]) = false := by
  decide

-- With `S₂ = (1, 3, 4)` every job is one unit late. Starting jobs `1` and `2` both at `2` on `M₁`
-- fails, and only the repeated starting time does; the starting times `(0, 1, 2)` pass.
example : check (dueOneThreeFour [] 3, [0, 2, 2], [1, 3, 4]) = false ∧
    check (dueOneThreeFour [] 3, [0, 1, 2], [1, 3, 4]) = true := by
  decide

end CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessMemNP

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespanMemNP

/-!
# Tests for the NP certificate of `FMPM|prec; p_ij = 1|C_max`

Two machines; stage `0` uses machine `0` and stage `1` either machine; two unit-time jobs. In
`example₀` job `0` precedes job `1` and the bound is `4`: job `0` runs at times `0` and `1`, job `1`
at times `2` and `3`. In `example₁` there is no precedence and the bound is `3`: job `0` runs at
times `0` and `1`, job `1` at times `1` and `2`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespan

private abbrev example₀ : MultipurposeFlowShopPrecedenceMakespanInstance :=
  (2, [[0], [0, 1]], [[1, 1], [1, 1]], [(0, 1)], 4)

private abbrev example₁ : MultipurposeFlowShopPrecedenceMakespanInstance :=
  (2, [[0], [0, 1]], [[1, 1], [1, 1]], [], 3)

-- The schedule of `example₀` above is accepted.
private theorem accepts_example :
    check (example₀, [[(0, 0), (1, 1)], [(2, 0), (3, 1)]]) = true := by
  decide

-- An accepted certificate gives a well-formed instance with a schedule meeting the bound.
example : WellFormed example₀ ∧ MultipurposeFlowShopPrecedenceMakespanFeasible example₀ :=
  sound _ _ accepts_example

-- Job `1` would start before job `0` completes.
example : check (example₀, [[(0, 0), (1, 1)], [(1, 0), (2, 1)]]) = false := by
  decide

-- Machine `1` is not in the machine set of stage `0`.
example : check (example₀, [[(0, 1), (1, 1)], [(2, 0), (3, 1)]]) = false := by
  decide

-- The missing entry of the second operation of job `0` reads as a start at time `0`.
example : check (example₀, [[(0, 0)], [(2, 0), (3, 1)]]) = false := by
  decide

-- The schedule of `example₁` above is accepted.
example : check (example₁, [[(0, 0), (1, 1)], [(1, 0), (2, 1)]]) = true := by
  decide

-- Both jobs would start on machine `0` at time `0`.
example : check (example₁, [[(0, 0), (1, 1)], [(0, 0), (2, 1)]]) = false := by
  decide

-- The two stages have the same machine set, listed in two orders.
example : check ((2, [[0, 1], [1, 0]], [[1, 1], [1, 1]], [], 3),
    [[(0, 0), (1, 1)], [(1, 0), (2, 1)]]) = false := by
  decide

example : multipurposeFlowShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP :=
  multipurposeFlowShopPrecedenceMakespan_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespan

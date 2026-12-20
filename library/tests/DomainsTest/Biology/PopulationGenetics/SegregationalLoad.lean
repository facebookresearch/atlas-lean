/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SegregationalLoad
import Mathlib.Tactic.NormNum

/-!
# Tests for the segregational load

With `s = t = 1` (both homozygotes lethal) the load is `1/2`, the largest possible value, and
complete inbreeding doubles it to `1`.
-/

namespace DomainsTest.Biology.PopulationGenetics.SegregationalLoad

open Domains.Biology.PopulationGenetics.SegregationalLoad

/-- Item 1 at `s = t = 1`: the mean viability at `p_e = 1/2` is `1 - 1/2`. -/
example : (1 : ℝ) - 1 * (1 / (1 + 1)) ^ 2 - 1 * (1 - 1 / (1 + 1)) ^ 2 = 1 - 1 * 1 / (1 + 1) :=
  (segregationalLoad 1 1 one_pos le_rfl one_pos le_rfl).1

example : (1 : ℝ) * 1 / (1 + 1) ≤ 1 / 2 :=
  (segregationalLoad 1 1 one_pos le_rfl one_pos le_rfl).2.2.1

/-- Item 3 at `s = t = 1` and `F = 1`: complete inbreeding doubles the load. -/
example :
    ((1 / (1 + 1) : ℝ) ^ 2 + 1 * (1 / (1 + 1)) * (1 - 1 / (1 + 1))) * (1 - 1) +
        2 * (1 / (1 + 1)) * (1 - 1 / (1 + 1)) * (1 - 1) * 1 +
        ((1 - 1 / (1 + 1)) ^ 2 + 1 * (1 / (1 + 1)) * (1 - 1 / (1 + 1))) * (1 - 1) =
      1 - (1 + 1) * (1 * 1 / (1 + 1)) :=
  (segregationalLoad 1 1 one_pos le_rfl one_pos le_rfl).2.2.2 1

end DomainsTest.Biology.PopulationGenetics.SegregationalLoad

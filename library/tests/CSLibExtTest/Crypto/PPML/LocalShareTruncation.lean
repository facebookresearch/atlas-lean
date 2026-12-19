/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PPML.LocalShareTruncation

/-!
# Examples of local share truncation

At width four, with `ℓx = 2` and `ℓD = 1`: the worked example `x = 15`, `r = 5`; party one's
reading of the share `0` as `2 ^ ℓ`; the two branches of the target, which truncates the signed
value toward zero; the residues `r` that fail at the two ends of the range of `x`, which all lie
outside `[2 ^ ℓx, 2 ^ ℓ - 2 ^ ℓx)`; and no truncation at `ℓD = 0`. At width two with `ℓx = 2`,
the target and the signed truncation differ.
-/

@[expose] public section

namespace Cslib.Crypto.PPML.LocalShareTruncation

-- The worked example: `x = 15` represents `-1`, `r = 5`, and both sides are `0` modulo `16`.
private theorem worked_example :
    truncShare₀ 4 1 ((15 : ZMod (2 ^ 4)) + 5) = 2 ∧ truncShare₁ 4 1 (-5 : ZMod (2 ^ 4)) = 14 ∧
      truncTarget 4 2 1 (15 : ZMod (2 ^ 4)) = 0 := by
  decide

-- Party one reads the share `0` as `16`, so it truncates it to `0`; reading it as `0` would give
-- `16 - 8 = 8`.
private theorem share_one_zero : truncShare₁ 4 1 (0 : ZMod (2 ^ 4)) = 0 := by
  decide

-- The two branches of the target meet the range of `x` at `4 = 2 ^ ℓx` and `12 = 2 ^ ℓ - 2 ^ ℓx`.
private theorem target_branches :
    truncTarget 4 2 1 (4 : ZMod (2 ^ 4)) = 2 ∧ truncTarget 4 2 1 (12 : ZMod (2 ^ 4)) = 14 := by
  decide

-- The target truncates the signed value toward zero: `12` represents `-4`, truncated to `-2`.
private theorem target_signed : (12 : ZMod (2 ^ 4)).valMinAbs = -4 ∧
    truncTarget 4 2 1 (12 : ZMod (2 ^ 4)) =
      (((12 : ZMod (2 ^ 4)).valMinAbs.tdiv (2 ^ 1) : ℤ) : ZMod (2 ^ 4)) :=
  ⟨by decide, truncTarget_eq_tdiv_valMinAbs (by norm_num) (Or.inr (by decide))⟩

-- The identity needs `ℓ ≥ ℓx + 1`: at `ℓ = ℓx = 2`, `x = 3` represents `-1`, which truncates
-- toward zero to `0`, but `3 ≤ 2 ^ ℓx` puts it in the first branch of the target, which gives `1`.
private theorem target_signed_needs_width :
    truncTarget 2 2 1 (3 : ZMod (2 ^ 2)) = 1 ∧ (3 : ZMod (2 ^ 2)).valMinAbs.tdiv (2 ^ 1) = 0 := by
  decide

-- At `x = 4` the residues that fail are exactly those from `12 = 2 ^ ℓ - 2 ^ ℓx` on, and at
-- `x = 12` exactly those below `4 = 2 ^ ℓx`: four each, within the bound `2 ^ (ℓx + 1) = 8`.
private theorem failures_at_ends :
    ({r : ZMod (2 ^ 4) | truncShare₀ 4 1 (4 + r) + truncShare₁ 4 1 (-r) - truncTarget 4 2 1 4 ∉
        ({-1, 0, 1} : Finset (ZMod (2 ^ 4)))} : Finset (ZMod (2 ^ 4))) = {12, 13, 14, 15} ∧
      ({r : ZMod (2 ^ 4) | truncShare₀ 4 1 (12 + r) + truncShare₁ 4 1 (-r) -
          truncTarget 4 2 1 12 ∉ ({-1, 0, 1} : Finset (ZMod (2 ^ 4)))} : Finset (ZMod (2 ^ 4))) =
        {0, 1, 2, 3} := by
  decide

-- At `x = 4` and `r = 13`, outside the interval, the reconstruction misses the target `2` by `8`.
private theorem failure_example :
    truncShare₀ 4 1 ((4 : ZMod (2 ^ 4)) + 13) + truncShare₁ 4 1 (-13 : ZMod (2 ^ 4)) = 10 := by
  decide

-- With `ℓD = 0` nothing is truncated.
private theorem no_truncation : ∀ y : ZMod (2 ^ 4),
    truncShare₀ 4 0 y = y ∧ truncShare₁ 4 0 y = y ∧ truncTarget 4 2 0 y = y := by
  decide

-- The deterministic claim applies to the worked example.
private theorem worked_example_claim : ∃ e ∈ ({-1, 0, 1} : Set ℤ),
    truncShare₀ 4 1 ((15 : ZMod (2 ^ 4)) + 5) + truncShare₁ 4 1 (-5) =
      truncTarget 4 2 1 15 + e :=
  (local_share_truncation (ℓD := 1) (by norm_num) (by norm_num) (Or.inr (by decide))).1 5
    (by decide) (by decide)

end Cslib.Crypto.PPML.LocalShareTruncation

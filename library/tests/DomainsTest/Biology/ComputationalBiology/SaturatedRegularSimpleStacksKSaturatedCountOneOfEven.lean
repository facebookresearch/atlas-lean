/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountOneOfEven
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the number of 1-saturated 2-regular simple stacks on an even number of vertices
-/

namespace DomainsTest.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountOneOfEven

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
open WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted

/-- On `2` and `4` vertices there is no 1-saturated stack, as `kSaturatedCount_small` says. -/
example : (kSaturatedCount 1 2 : ℚ) = 0 ∧ (kSaturatedCount 1 4 : ℚ) = 0 := by
  rw [kSaturatedCount_one_of_even 2 ⟨1, rfl⟩ (by omega),
    kSaturatedCount_one_of_even 4 ⟨2, rfl⟩ (by omega)]
  norm_num

/-- On `6` vertices the 1-saturated stacks are the single arcs `(1, 4)` and `(3, 6)`:
$4 \cdot 2 \cdot 2304 / 9216 = 2$. -/
example : kSaturatedCount 1 6 = 2 := by
  have h : (kSaturatedCount 1 6 : ℚ) = 2 := by
    rw [kSaturatedCount_one_of_even 6 ⟨3, rfl⟩ (by omega)]
    norm_num
  exact_mod_cast h

/-- On `8`, `10` and `12` vertices there are `26`, `123` and `395` of them. -/
example : kSaturatedCount 1 8 = 26 ∧ kSaturatedCount 1 10 = 123 ∧ kSaturatedCount 1 12 = 395 := by
  have h8 : (kSaturatedCount 1 8 : ℚ) = 26 := by
    rw [kSaturatedCount_one_of_even 8 ⟨4, rfl⟩ (by omega)]
    norm_num
  have h10 : (kSaturatedCount 1 10 : ℚ) = 123 := by
    rw [kSaturatedCount_one_of_even 10 ⟨5, rfl⟩ (by omega)]
    norm_num
  have h12 : (kSaturatedCount 1 12 : ℚ) = 395 := by
    rw [kSaturatedCount_one_of_even 12 ⟨6, rfl⟩ (by omega)]
    norm_num
  exact ⟨by exact_mod_cast h8, by exact_mod_cast h10, by exact_mod_cast h12⟩

/-- In terms of the number `K` of arcs, on `2 * K + 4` vertices. -/
example (K : ℕ) : (kSaturatedCount 1 (2 * K + 4) : ℚ) =
    (2 * K + 2) * (2 * K) / 9216 * ((2 * K + 4) ^ 4 + 12 * (2 * K + 4) ^ 3 +
      68 * (2 * K + 4) ^ 2 - 288 * (2 * K + 4) - 2304) := by
  rw [kSaturatedCount_one_of_even (2 * K + 4) ⟨K + 2, by ring⟩ (by omega)]
  push_cast
  ring

end DomainsTest.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountOneOfEven

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountOneOfOdd
import Mathlib.Tactic.NormNum

/-!
# Tests for the number of 1-saturated 2-regular simple stacks on an odd number of vertices

* `kSaturatedCount_one_of_odd` gives `0` at `n = 3`, as `kSaturatedCount_small` computes, and
  `4`, `17` and `46` at `n = 5`, `7` and `9`.
* At `n = 5` the value `4` agrees with a direct evaluation of the definition by `decide`.
-/

namespace DomainsTest.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountOneOfOdd

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
open WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted

/-- The closed form vanishes at `n = 3`, in agreement with `kSaturatedCount_small`. -/
example : (kSaturatedCount 1 3 : ℚ) = 0 := by
  rw [kSaturatedCount_one_of_odd 3 ⟨1, rfl⟩ le_rfl]
  norm_num

/-- On `5` vertices there are `4` 1-saturated 2-regular simple stacks. -/
example : kSaturatedCount 1 5 = 4 := by
  have h := kSaturatedCount_one_of_odd 5 ⟨2, rfl⟩ (by omega)
  norm_num at h
  exact_mod_cast h

/-- On `7` vertices there are `17` 1-saturated 2-regular simple stacks. -/
example : kSaturatedCount 1 7 = 17 := by
  have h := kSaturatedCount_one_of_odd 7 ⟨3, rfl⟩ (by omega)
  norm_num at h
  exact_mod_cast h

/-- On `9` vertices there are `46` 1-saturated 2-regular simple stacks. -/
example : (kSaturatedCount 1 9 : ℚ) = 46 := by
  rw [kSaturatedCount_one_of_odd 9 ⟨4, rfl⟩ (by omega)]
  norm_num

/-- The value on `5` vertices, evaluated from the definition. -/
example : kSaturatedCount 1 5 = 4 := by
  rw [kSaturatedCount_eq 1 5 (by omega), saturatedCount, structures_unit_eq]
  decide

end DomainsTest.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountOneOfOdd

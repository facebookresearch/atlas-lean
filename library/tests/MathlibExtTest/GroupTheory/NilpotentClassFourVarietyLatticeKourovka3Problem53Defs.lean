/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Defs

namespace MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted

/-- The whole free group is fully invariant. -/
example : IsFullyInvariant (⊤ : Subgroup (FreeGroup ℕ)) := by
  simp [IsFullyInvariant]

/-- The trivial subgroup is fully invariant. -/
example : IsFullyInvariant (⊥ : Subgroup (FreeGroup ℕ)) := by
  simp [IsFullyInvariant]

/-- The whole free group is the law subgroup of the trivial variety, so it is well formed. -/
example : IsNilpotentClassFourLawSubgroup (⊤ : Subgroup (FreeGroup ℕ)) := by
  simp [IsNilpotentClassFourLawSubgroup, IsFullyInvariant]

/-- The predicate unfolds to its two conditions. -/
example (H : Subgroup (FreeGroup ℕ)) :
    IsNilpotentClassFourLawSubgroup H =
      (IsFullyInvariant H ∧ (⊤ : Subgroup (FreeGroup ℕ)).lowerCentralSeries 4 ≤ H) := rfl

/-- The distributivity statement unfolds to its definition. -/
example : nilpotentClassFourVarietyLatticeDistributive =
    ∀ U V W : Subgroup (FreeGroup ℕ), IsNilpotentClassFourLawSubgroup U →
      IsNilpotentClassFourLawSubgroup V → IsNilpotentClassFourLawSubgroup W →
      U ⊓ (V ⊔ W) = (U ⊓ V) ⊔ (U ⊓ W) := rfl

end MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted

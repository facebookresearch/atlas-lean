/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53

open MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted

-- The refutation gives three law subgroups for which the inclusion that holds in every lattice is
-- strict.
example : ∃ U V W : Subgroup (FreeGroup ℕ), IsNilpotentClassFourLawSubgroup U ∧
    IsNilpotentClassFourLawSubgroup V ∧ IsNilpotentClassFourLawSubgroup W ∧
    U ⊓ V ⊔ U ⊓ W < U ⊓ (V ⊔ W) := by
  by_contra! h
  refine nilpotentClassFourVarietyLatticeDistributive_refuted fun U V W hU hV hW ↦ ?_
  exact (le_inf_sup.eq_of_not_lt (h U V W hU hV hW)).symm

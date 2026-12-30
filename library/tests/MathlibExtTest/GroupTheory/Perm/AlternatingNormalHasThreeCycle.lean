/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Perm.AlternatingNormalHasThreeCycle
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# Tests for 3-cycles in nontrivial normal subgroups of an alternating group

The theorem applies at the endpoint degree five. In degree four its conclusion fails: the Klein
four-subgroup of the alternating group of `Fin 4` is normal and nontrivial and contains no
3-cycle.
-/

namespace MathlibExtTest.GroupTheory.Perm.AlternatingNormalHasThreeCycle

open Equiv Equiv.Perm MetaMathlibExt

-- The normal closure of the double transposition `(0 1)(2 3)` in `A_5` contains a 3-cycle.
example (g : alternatingGroup (Fin 5)) (hg : (g : Perm (Fin 5)) = swap 0 1 * swap 2 3) :
    ∃ h ∈ Subgroup.normalClosure {g}, IsThreeCycle (h : Perm (Fin 5)) := by
  refine exists_isThreeCycle_mem_of_alternatingGroup_normal 5 le_rfl _
    Subgroup.normalClosure_normal fun h => ?_
  have hg1 : g = 1 := (Subgroup.mem_bot).1 (h ▸ Subgroup.subset_normalClosure rfl)
  rw [hg1] at hg
  exact absurd hg (by decide)

-- The hypothesis `5 ≤ n` cannot be weakened to `4 ≤ n`.
example : ∃ N : Subgroup (alternatingGroup (Fin 4)), N.Normal ∧ N ≠ ⊥ ∧
    ¬ ∃ g ∈ N, IsThreeCycle (g : Perm (Fin 4)) := by
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have hcard := alternatingGroup.kleinFour_card_of_card_eq_four h4
  refine ⟨alternatingGroup.kleinFour (Fin 4), alternatingGroup.normal_kleinFour h4, ?_, ?_⟩
  · intro h
    rw [h, Subgroup.card_bot] at hcard
    omega
  · rintro ⟨g, hg, h3⟩
    have hdvd := Subgroup.orderOf_dvd_natCard _ hg
    rw [hcard, ← Subgroup.orderOf_coe, h3.orderOf] at hdvd
    omega

end MathlibExtTest.GroupTheory.Perm.AlternatingNormalHasThreeCycle

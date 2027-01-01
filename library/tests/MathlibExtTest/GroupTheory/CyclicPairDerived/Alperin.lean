/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicPairDerived.Alperin
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# The derived length bound for the symmetric group on three letters
-/

open MathlibExt.GroupTheory.AlperinGroupDerivedLengthKourovka18Problem33Wanted

example : ∀ (G : Type) [Group G] [Finite G], IsAlperinGroup G →
    Subgroup.derivedSeries G 6 = ⊥ :=
  alperinGroupDerivedLengthAtMostSix_holds

example : Subgroup.derivedSeries (Equiv.Perm (Fin 3)) 6 = ⊥ := by
  apply alperinGroupDerivedLengthAtMostSix_holds
  intro x y
  have : IsCyclic (alternatingGroup (Fin 3)) :=
    alternatingGroup.isCyclic_iff_card_le_three.mpr (by simp)
  have h : ⁅Subgroup.closure {x, y}, Subgroup.closure {x, y}⁆ ≤ alternatingGroup (Fin 3) :=
    (Subgroup.commutator_mono le_top le_top).trans alternatingGroup.commutator_perm_le
  exact isCyclic_of_injective _ (Subgroup.inclusion_injective h)

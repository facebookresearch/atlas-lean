/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupCharacteristicSimpleQuotientKourovka6Problem45
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

open MathlibExt.GroupTheory.FreeGroupCharacteristicSimpleQuotientKourovka6Problem45Wanted

-- The least allowed rank gives all three conclusions for the same subgroup.
example : ∃ (N : Subgroup (FreeGroup (Fin 2))) (_ : N.Normal), N.Characteristic ∧
    Infinite (FreeGroup (Fin 2) ⧸ N) ∧ IsSimpleGroup (FreeGroup (Fin 2) ⧸ N) :=
  freeGroupInfiniteSimpleCharacteristicQuotient_holds 2 le_rfl

-- A rank-one quotient is cyclic, so simplicity forces prime cardinality.
example (N : Subgroup (FreeGroup (Fin 1))) [N.Normal] [IsSimpleGroup (FreeGroup (Fin 1) ⧸ N)] :
    ¬ Infinite (FreeGroup (Fin 1) ⧸ N) := by
  have : IsCyclic (FreeGroup (Fin 1)) := FreeGroup.isCyclic_iff_subsingleton.mpr inferInstance
  have : IsCyclic (FreeGroup (Fin 1) ⧸ N) :=
    isCyclic_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  let : CommGroup (FreeGroup (Fin 1) ⧸ N) := IsCyclic.commGroup
  intro h
  exact (IsSimpleGroup.prime_card (α := FreeGroup (Fin 1) ⧸ N)).ne_zero
    Nat.card_eq_zero_of_infinite

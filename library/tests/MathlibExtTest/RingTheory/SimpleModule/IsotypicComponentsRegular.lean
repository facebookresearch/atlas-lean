/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.SimpleModule.IsotypicComponentsRegular
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Tests for isotypic components of the regular module

The hypothesis of `isotypicComponents_regularModule` holds for every semisimple ring, for example
for a field. Over a field `F` the whole ring is a minimal nonzero two-sided ideal, so it is a
nonzero isotypic component of the regular module.
-/

universe u

namespace MathlibExtTest.RingTheory.SimpleModule.IsotypicComponentsRegular

open MetaMathlibExt

-- Every module over a semisimple ring is the internal direct sum of simple submodules.
@[nolint unusedArguments]
theorem hyp_of_isSemisimpleRing (F A : Type u) [Field F] [Ring A] [Algebra F A]
    [IsSemisimpleRing A] :
    ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module F M] [IsScalarTower F A M]
      [FiniteDimensional F M], ∃ (ι : Type u) (S : ι → Submodule A M),
        (∀ i, IsSimpleModule A (S i)) ∧ iSupIndep S ∧ ⨆ i, S i = ⊤ := by
  intro M _ _ _ _ _
  obtain ⟨s, hind, htop, hsimple⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top A M
  exact ⟨s, (↑), fun i => hsimple i i.2, (sSupIndep_iff s).mp hind, by rw [← sSup_eq_iSup', htop]⟩

-- Over a field, the whole ring is a nonzero isotypic component of the regular module.
example (F : Type u) [Field F] :
    ∃ S : Submodule F F, IsSimpleModule F S ∧ (⊤ : Submodule F F) = isotypicComponent F F S :=
  ((isotypicComponents_regularModule (F := F) (A := F) (hyp_of_isSemisimpleRing F F)).1 ⊤).mpr
    ⟨inferInstance, top_ne_bot, fun J _ hJ0 _ => (Ideal.eq_bot_or_top J).resolve_left hJ0⟩

-- Over a field, the whole ring is the sum of an independent set of isotypic components.
example (F : Type u) [Field F] :
    ∃ s : Set (Submodule F F),
      (∀ c ∈ s, ∃ S : Submodule F F, IsSimpleModule F S ∧ c = isotypicComponent F F S) ∧
        sSupIndep s ∧ (⊤ : Submodule F F) = sSup s :=
  (isotypicComponents_regularModule (F := F) (A := F) (hyp_of_isSemisimpleRing F F)).2 ⊤
    inferInstance

end MathlibExtTest.RingTheory.SimpleModule.IsotypicComponentsRegular

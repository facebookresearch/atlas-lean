/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NonamenableBranchGroupWithoutFreeSubgroup
import MathlibExt.GroupTheory.TorsionNonamenableGroup

open MathlibExt.GroupTheory
open MathlibExt.GroupTheory.FinitelyGeneratedBranchGroupsKourovka15Problem14Wanted

-- The statement, with the free subgroup written out.
example : ∃ (G : Type) (_ : Group G), Group.FG G ∧ IsBranchGroup G ∧ ¬ IsAmenable G ∧
    ¬ ∃ f : FreeGroup (Fin 2) →* G, Function.Injective f :=
  fgNonamenableBranchGroupWithoutFreeSubgroup_holds

-- The witness answers part (a) of the problem without using a free subgroup.
example : fgNonamenableBranchGroup := by
  obtain ⟨G, hG, hfg, hbranch, hna, -⟩ := fgNonamenableBranchGroupWithoutFreeSubgroup_holds
  exact ⟨G, hG, hfg, hbranch, hna⟩

-- The torsion group behind the construction is infinite, since finite groups are amenable.
example : ∃ (G : Type) (_ : Group G), Infinite G ∧ Group.FG G ∧ IsMulTorsion G := by
  obtain ⟨G, _, hfg, -, -, htor, hna⟩ :=
    TorsionNonamenableGroup.exists_fg_perfect_residuallyFinite_torsion_not_isAmenable
  exact ⟨G, inferInstance, not_finite_iff_infinite.mp fun _ => hna (isAmenable_of_finite G), hfg,
    htor⟩

-- A finite subset of a residually finite group embeds in a finite quotient, here of a product.
example (T : Finset (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4))) :
    ∃ H : Subgroup (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4)), H.Normal ∧
      Set.InjOn (QuotientGroup.mk (s := H)) T := by
  obtain ⟨H, hH, -, h⟩ := TorsionNonamenableGroup.exists_finiteIndex_injOn T
  exact ⟨H, hH, fun b hb c hc hbc => h b hb c hc (QuotientGroup.eq.mp hbc)⟩

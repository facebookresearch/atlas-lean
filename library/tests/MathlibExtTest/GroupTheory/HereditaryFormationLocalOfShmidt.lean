/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.HereditaryFormationLocalOfShmidt

open MathlibExt.GroupTheory.HereditaryFormationShmidtLocalKourovka11Problem91Wanted

variable {F : GroupClass}
    (hc : ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → ¬ IsSimpleGroup G →
      IsMinimalNon F G → IsShmidtGroup G)

include hc

/-- Saturation also lifts membership across any normal subgroup contained in the Frattini
subgroup. -/
example (hf : IsHereditarySolubleFormation F) (G : Type) [Group G] [Finite G]
    [Group.IsSolvable G] (N : Subgroup G) [N.Normal] (hn : N ≤ frattini G) (hg : F (G ⧸ N)) :
    F G := by
  apply hereditaryFormationLocalOfShmidt_holds F hf hc G inferInstance
  exact hf.of_mulEquiv _ _ (QuotientGroup.quotientQuotientEquivQuotient N (frattini G) hn)
    (hf.quotient (G ⧸ N) _ hg)

/-- The hypothesis on non-simple minimal non-members already excludes the empty class. -/
example (G : Type) [Group G] [Subsingleton G] : F G := by
  by_contra h
  have hns : ¬ IsSimpleGroup G := fun _ => false_of_nontrivial_of_subsingleton G
  have hm : IsMinimalNon F G := ⟨h, fun H hH => (hH (Subsingleton.elim _ _)).elim⟩
  exact (hc G inferInstance hns hm).2.1 inferInstance

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MinimalRelationModulesKourovka4Problem54

/-!
# A pair of minimal presentations with non-isomorphic relation modules
-/

open MathlibExt.GroupTheory.MinimalRelationModulesKourovka4Problem54Wanted

example : ∃ (G : Type) (_ : Group G) (_ : Finite G)
    (p q : FreeGroup (Fin (Group.rank G)) →* G),
    Function.Surjective p ∧ Function.Surjective q ∧ ¬ RelationModulesIsomorphic p q := by
  classical
  by_contra h
  apply minimalRelationModulesIsomorphic_refuted
  intro G inst fin p q hp hq
  by_contra hn
  exact h ⟨G, inst, fin, p, q, hp, hq, hn⟩

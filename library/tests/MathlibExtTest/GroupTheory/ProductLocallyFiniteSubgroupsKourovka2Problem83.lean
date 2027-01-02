/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ProductLocallyFiniteSubgroupsKourovka2Problem83

open MathlibExt.GroupTheory.ProductLocallyFiniteSubgroupsKourovka2Problem83Wanted

-- A counterexample must have two proper factors and an infinite finitely generated subgroup.
example : ∃ (G : Type) (_ : Group G), IsMulTorsion G ∧
    ∃ A B : Subgroup G, A ≠ ⊤ ∧ B ≠ ⊤ ∧
      IsLocallyFiniteSubgroup A ∧ IsLocallyFiniteSubgroup B ∧
      (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) ∧
      ∃ s : Finset G, (Subgroup.closure (s : Set G) : Set G).Infinite := by
  by_contra h
  apply periodicProductLocallyFiniteIsLocallyFinite_refuted
  intro G inst torsion A B ha hb product s hs
  by_cases ea : A = ⊤
  · subst A
    exact ha s hs
  by_cases eb : B = ⊤
  · subst B
    exact hb s hs
  by_contra infinite
  exact h ⟨G,inst,torsion,A,B,ea,eb,ha,hb,product,s,infinite⟩

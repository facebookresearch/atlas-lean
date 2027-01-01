/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.HomomorphicImagesAxiomatizableKourovka1Problem68

open MathlibExt.ModelTheory.HomomorphicImagesAxiomatizableKourovka1Problem68Wanted

example (K : ∀ (G : Type) [Group G], Prop) (G : Type) [Group G] (h : K G) :
    homomorphicImages K G :=
  ⟨G, inferInstance, MonoidHom.id G, h, Function.surjective_id⟩

example : ∃ K : ∀ (G : Type) [Group G], Prop,
    IsAxiomatizable K ∧ ¬ IsAxiomatizable (homomorphicImages K) := by
  by_contra h
  apply homomorphicImagesOfAxiomatizableClassAxiomatizable_refuted
  intro K hK
  exact Classical.byContradiction fun hn => h ⟨K, hK, hn⟩

#print axioms homomorphicImagesOfAxiomatizableClassAxiomatizable_refuted

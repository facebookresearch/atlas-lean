/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.InitialEvaluationCylinder.CoreHomotopy

open CategoryTheory SSet
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open MathlibExt.AlgebraicTopology NativeSZeroFoldModels QuasicategoricalModels
open InitialEvaluationCylinder

-- The strict identity passes the categorical test by a degenerate natural equivalence.
example (X : SSet) : CategoricalWeakEquivalence (𝟙 X) := by
  apply weak_of_section _ (𝟙 X) (Category.id_comp _)
  rw [Category.id_comp]
  let a := mappingZero X X (𝟙 X)
  exact ⟨_, identity_edge_isEquivalence _ a,
    (mapping X X).δ_comp_σ_succ'_apply (j := 1) (i := 0) rfl a,
    (mapping X X).δ_comp_σ_self'_apply (j := 0) (i := 0) rfl a⟩

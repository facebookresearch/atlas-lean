/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.InitialEvaluationCylinder.Section

open CategoryTheory SSet
open MathlibExt.AlgebraicTopology InitialEvaluationCylinder StableInfinityMappingSpaceMaps

-- Both witnesses live in the full simplicial mapping object, including for the empty set.
example (X : SSet) :
    ∃ g : X ⟶ X, g ≫ 𝟙 X = 𝟙 X ∧ NaturallyEquivalentMaps (𝟙 X ≫ g) (𝟙 X) :=
  InitialEvaluationCylinder.split _ (fun _ ↦ by infer_instance)

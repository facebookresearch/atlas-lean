/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResiduePointFieldSplitting

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    (U : (Spec (.of L)).Etale) (z : Spec (.of Ω) ⟶ U.left)
    (hz : z ≫ U.hom = Spec.algebraMap L Ω)

include hz in
example : ∃ E : IntermediateField L Ω, Module.Finite L E ∧ Algebra.IsSeparable L E ∧
    ∃ u : Spec (.of E) ⟶ U.left, Spec.algebraMap E Ω ≫ u = z ∧
      u ≫ U.hom = Spec.algebraMap L E := by
  obtain ⟨E, hf, hs, u, hu⟩ := fieldEtaleRefinement U z hz
  have := Flat.epi_of_flat_of_surjective (Spec.algebraMap E Ω)
  refine ⟨E, hf, hs, u, hu, (cancel_epi (Spec.algebraMap E Ω)).mp ?_⟩
  rw [← Category.assoc, hu, hz]
  simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]

example [IsPurelyInseparable L Ω] {V : Type} [Field V] [Algebra L V]
    [Module.Finite L V] [Algebra.IsSeparable L V] :
    ∃ (H : Type) (_ : Field H),
      Nonempty (Spec (.of H) ≅ Limits.pullback (Spec.algebraMap L V) (Spec.algebraMap L Ω)) := by
  have := etaleSpecOfSeparable L V
  exact pureComponentSpec _

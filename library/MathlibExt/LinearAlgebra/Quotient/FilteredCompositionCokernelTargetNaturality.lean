/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelTransport

/-!
# Target postcomposition and natural transformations of residual comparisons

The residual comparison is coherent under postcomposition of zero-preserving
functors, even without cokernel preservation. A natural transformation between
target functors induces the corresponding cokernel square and commutes with
the residual readout. These are map equalities, with no invertibility input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uP uD vD uE vE

open CategoryTheory CategoryTheory.Limits

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  (F : Submodule R M) (G : Submodule R N) (H : Submodule R P)
  (hF : F ≤ G.comap f) (hG : G ≤ H.comap g)
  (L L' : ModuleCat.{uM} R ⥤ D)
  [L.PreservesZeroMorphisms] [L'.PreservesZeroMorphisms]
  [HasCokernel (L.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)))]
  [HasCokernel (L'.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)))]

/-- A target natural transformation gives the map between the two mapped
comparison cokernels. Its input square is the naturality square at the
composition comparison, so no inverse coefficient component is required.
-/
def compositionResidualTargetMap (η : L ⟶ L') :
    cokernel (L.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) ⟶
      cokernel (L'.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) :=
  cokernel.map (L.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)))
    (L'.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)))
    (η.app (ModuleCat.of R (f.StrictnessObstruction F G)))
    (η.app (ModuleCat.of R ((g.comp f).StrictnessObstruction F H)))
    (η.naturality (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)))

/-- The target map reads the natural transformation at the obstruction
module on the chosen cokernel projection.
-/
@[reassoc]
theorem compositionResidualTargetMap_π (η : L ⟶ L') :
    cokernel.π (L.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) ≫
        f.compositionResidualTargetMap g F G H hG L L' η =
      η.app (ModuleCat.of R ((g.comp f).StrictnessObstruction F H)) ≫
        cokernel.π (L'.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) := by
  rw [compositionResidualTargetMap, cokernel.π_desc]

/-- The target natural-transformation square commutes with the residual
readout before any functor is assumed to preserve cokernels.
-/
theorem compositionResidualTargetMap_comparison (η : L ⟶ L') :
    f.compositionResidualTargetMap g F G H hG L L' η ≫
        f.compositionResidualComparison g F G H hF hG L' =
      f.compositionResidualComparison g F G H hF hG L ≫
        η.app (ModuleCat.of R (f.CompositionResidual g F G H)) := by
  apply (cancel_epi
    (cokernel.π (L.map (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))))).mp
  rw [← Category.assoc, compositionResidualTargetMap_π, Category.assoc,
    compositionResidualComparison_π, ← Category.assoc, compositionResidualComparison_π]
  exact (η.naturality (ModuleCat.ofHom (f.compositionResidualProjection g F G H))).symm

section Postcompose

variable (K : D ⥤ E) [K.PreservesZeroMorphisms]
  [HasCokernel (K.map (L.map (ModuleCat.ofHom
    (f.compositionObstructionMap g F G H hG))))]

/-- Postcomposition factors the total residual comparison through the
second functor's cokernel comparison and the mapped first residual readout.
-/
theorem compositionResidualComparison_postcompose :
    f.compositionResidualComparison g F G H hF hG (L ⋙ K) =
      cokernelComparison (L.map (ModuleCat.ofHom
        (f.compositionObstructionMap g F G H hG))) K ≫
      K.map (f.compositionResidualComparison g F G H hF hG L) := by
  apply (cancel_epi (cokernel.π ((L ⋙ K).map
    (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))))).mp
  rw [compositionResidualComparison_π, ← Category.assoc, π_comp_cokernelComparison,
    ← K.map_comp, compositionResidualComparison_π]
  rfl

end Postcompose

end LinearMap

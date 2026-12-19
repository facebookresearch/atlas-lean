/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangePreimageQuotient
public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelDetection

/-!
# The published composition residual in filtered-range coordinates

Postcomposition by the original map g induces a map between the native
filtered-range cokernels of f and gf. The original-preimage charts identify
this map with the published composition obstruction map. Native transport
of cokernels therefore identifies its cokernel with the existing residual
quotient, preserving the original residual projection. This derives the
strictness criterion for gf from actual strictness of f.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M N P : Type uM} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module R M] [Module R N] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  (F : Submodule R M) (G : Submodule R N) (H : Submodule R P)
  (hF : F ≤ G.comap f) (hG : G ≤ H.comap g)

/-- Postcomposition by g induces the actual map of native filtered-range cokernels. -/
def compositionFilteredRangeCokernelMap : f.filteredRangeCokernel F G hF ⟶
    (g.comp f).filteredRangeCokernel F H (f.filteredCompositionSource_le g F G H hF hG) :=
  (f.compositionStrictnessSquare g F G H hG).filteredRangeCokernelMap hF
    (f.filteredCompositionSource_le g F G H hF hG)

/-- The two constructed preimage charts retain the published composition obstruction map. -/
@[reassoc]
theorem compositionFilteredRangeCokernelMap_square :
    ModuleCat.ofHom (f.compositionObstructionMap g F G H hG) ≫
        ((g.comp f).filteredRangeObstructionIso F H
          (f.filteredCompositionSource_le g F G H hF hG)).hom =
      (f.filteredRangeObstructionIso F G hF).hom ≫
        f.compositionFilteredRangeCokernelMap g F G H hF hG :=
  f.filteredRangeObstructionIso_naturality F G hF
    (f.compositionStrictnessSquare g F G H hG)
    (f.filteredCompositionSource_le g F G H hF hG)

/-- Native cokernel transport changes the published comparison to filtered-range coordinates. -/
def compositionFilteredRangeCokernelTransportIso :
    cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)) ≅
      cokernel (f.compositionFilteredRangeCokernelMap g F G H hF hG) :=
  cokernel.mapIso (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))
    (f.compositionFilteredRangeCokernelMap g F G H hF hG)
    (f.filteredRangeObstructionIso F G hF)
    ((g.comp f).filteredRangeObstructionIso F H
      (f.filteredCompositionSource_le g F G H hF hG))
    (f.compositionFilteredRangeCokernelMap_square g F G H hF hG)

/-- The filtered-range comparison has the existing composition residual as its native cokernel. -/
def compositionFilteredRangeResidualIso :
    cokernel (f.compositionFilteredRangeCokernelMap g F G H hF hG) ≅
      ModuleCat.of R (f.CompositionResidual g F G H) :=
  (f.compositionFilteredRangeCokernelTransportIso g F G H hF hG).symm ≪≫
    f.compositionResidualCokernelIso g F G H hF hG

/-- The transported residual chart keeps the published original-preimage projection. -/
@[reassoc]
theorem compositionFilteredRangeResidualIso_π :
    cokernel.π (f.compositionFilteredRangeCokernelMap g F G H hF hG) ≫
        (f.compositionFilteredRangeResidualIso g F G H hF hG).hom =
      ((g.comp f).filteredRangeObstructionIso F H
          (f.filteredCompositionSource_le g F G H hF hG)).inv ≫
        ModuleCat.ofHom (f.compositionResidualProjection g F G H) := by
  change cokernel.π (f.compositionFilteredRangeCokernelMap g F G H hF hG) ≫
      cokernel.map _ _ (f.filteredRangeObstructionIso F G hF).inv
        ((g.comp f).filteredRangeObstructionIso F H
          (f.filteredCompositionSource_le g F G H hF hG)).inv _ ≫
      (f.compositionResidualCokernelIso g F G H hF hG).hom = _
  rw [← Category.assoc]
  simp only [cokernel.map, cokernel.π_desc, Category.assoc,
    compositionResidualCokernelIso_π]

/-- Vanishing of the range-comparison cokernel is vanishing of the existing residual quotient. -/
theorem compositionFilteredRangeCokernel_isZero_iff_residual :
    IsZero (cokernel (f.compositionFilteredRangeCokernelMap g F G H hF hG)) ↔
      Subsingleton (f.CompositionResidual g F G H) := by
  have he : IsZero (cokernel (f.compositionFilteredRangeCokernelMap g F G H hF hG)) ↔
      IsZero (cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) :=
    ⟨fun hz => hz.of_iso (f.compositionFilteredRangeCokernelTransportIso g F G H hF hG),
      fun hz => hz.of_iso (f.compositionFilteredRangeCokernelTransportIso g F G H hF hG).symm⟩
  exact he.trans (f.compositionCokernel_isZero_iff_residual g F G H hF hG)

/-- The range-comparison cokernel vanishes exactly at the original composite preimage equality. -/
theorem compositionFilteredRangeCokernel_isZero_iff_preimage :
    IsZero (cokernel (f.compositionFilteredRangeCokernelMap g F G H hF hG)) ↔
      H.comap (g.comp f) = G.comap f ⊔ (g.comp f).ker := by
  have he : IsZero (cokernel (f.compositionFilteredRangeCokernelMap g F G H hF hG)) ↔
      IsZero (cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) :=
    ⟨fun hz => hz.of_iso (f.compositionFilteredRangeCokernelTransportIso g F G H hF hG),
      fun hz => hz.of_iso (f.compositionFilteredRangeCokernelTransportIso g F G H hF hG).symm⟩
  exact he.trans (f.compositionCokernel_isZero_iff_preimage g F G H hF hG)

/-- For strict f, strictness of gf is the zero-cokernel criterion in actual range coordinates. -/
theorem isStrictAt_comp_iff_isZero_filteredRangeCompositionCokernel
    (hf : f.IsStrictAt F G) :
    (g.comp f).IsStrictAt F H ↔
      IsZero (cokernel (f.compositionFilteredRangeCokernelMap g F G H hF hG)) := by
  have he : IsZero (cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))) ↔
      IsZero (cokernel (f.compositionFilteredRangeCokernelMap g F G H hF hG)) :=
    ⟨fun hz => hz.of_iso (f.compositionFilteredRangeCokernelTransportIso g F G H hF hG).symm,
      fun hz => hz.of_iso (f.compositionFilteredRangeCokernelTransportIso g F G H hF hG)⟩
  exact (f.isStrictAt_comp_iff_isZero_compositionCokernel g F G H hF hG hf).trans he

end LinearMap

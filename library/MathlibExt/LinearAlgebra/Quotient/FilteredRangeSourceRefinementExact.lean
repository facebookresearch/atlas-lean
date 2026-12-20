/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeSourceRefinementKernel
public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeComparisonElements
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The source-refinement sequence in native cokernel coordinates

The relative layer of two filtered images maps into the original native
cokernel. Source refinement maps that cokernel onto the refined cokernel.
The native quotient row and the two canonical cokernel charts construct
this short exact sequence, including its original representative maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) (F₀ F₁ : Submodule R M) (G : Submodule R N)
  (hF : F₀ ≤ F₁) (h₁ : F₁ ≤ G.comap f)

/-- The source-refinement factor square in the inverse native quotient charts. -/
@[reassoc]
theorem filteredRangeSourceRefinementCokernelMap_inv_square :
    (f.filteredRangeCokernelQuotientIso F₀ G (hF.trans h₁)).inv ≫
        f.filteredRangeSourceRefinementCokernelMap F₀ F₁ G hF h₁ =
      ModuleCat.ofHom (Submodule.factor (f.filteredRangeSourceImage_le F₀ F₁ G hF h₁)) ≫
        (f.filteredRangeCokernelQuotientIso F₁ G h₁).inv := by
  apply (cancel_mono (f.filteredRangeCokernelQuotientIso F₁ G h₁).hom).1
  rw [Category.assoc, filteredRangeSourceRefinementCokernelMap_square,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The original relative image layer included into the original native range cokernel. -/
def filteredRangeSourceLayerInclusion :
    ModuleCat.of R (f.filteredRangeSourceImageLayer F₀ F₁ G hF h₁) ⟶
      f.filteredRangeCokernel F₀ G (hF.trans h₁) :=
  ModuleCat.ofHom
      (Submodule.relativeQuotientInclusion (f.filteredRangeSourceImage_le F₀ F₁ G hF h₁)) ≫
    (f.filteredRangeCokernelQuotientIso F₀ G (hF.trans h₁)).inv

/-- The original relative-layer representative has its original native cokernel image. -/
theorem filteredRangeSourceLayerInclusion_mk
    (y : (f.filteredRangeComparison F₁ G h₁).range) :
    f.filteredRangeSourceLayerInclusion F₀ F₁ G hF h₁
        (Submodule.Quotient.mk y) =
      cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F₀ G (hF.trans h₁)))
        (y : f.range ⊓ G) := by
  change (f.filteredRangeCokernelQuotientIso F₀ G (hF.trans h₁)).inv
    (Submodule.relativeQuotientInclusion (f.filteredRangeSourceImage_le F₀ F₁ G hF h₁)
      (Submodule.Quotient.mk y)) = _
  rw [Submodule.relativeQuotientInclusion_mk]
  exact f.filteredRangeCokernelQuotientIso_inv_apply_mk F₀ G (hF.trans h₁) _

/-- The original relative layer is killed by the actual source-refinement map. -/
@[reassoc]
theorem filteredRangeSourceLayerInclusion_comp :
    f.filteredRangeSourceLayerInclusion F₀ F₁ G hF h₁ ≫
      f.filteredRangeSourceRefinementCokernelMap F₀ F₁ G hF h₁ = 0 := by
  unfold filteredRangeSourceLayerInclusion
  rw [Category.assoc, filteredRangeSourceRefinementCokernelMap_inv_square,
    ← Category.assoc]
  have hz := (f.filteredRangeSourceRefinementRow F₀ F₁ G hF h₁).zero
  rw [hz, Limits.zero_comp]

/-- The actual source-refinement row of the original native range cokernels. -/
def filteredRangeSourceRefinementNativeRow : ShortComplex (ModuleCat.{uM} R) :=
  ShortComplex.mk (f.filteredRangeSourceLayerInclusion F₀ F₁ G hF h₁)
    (f.filteredRangeSourceRefinementCokernelMap F₀ F₁ G hF h₁)
    (f.filteredRangeSourceLayerInclusion_comp F₀ F₁ G hF h₁)

/-- The existing native relative quotient sequence in the two original cokernel charts. -/
def filteredRangeSourceRefinementNativeRowIso :
    f.filteredRangeSourceRefinementRow F₀ F₁ G hF h₁ ≅
      f.filteredRangeSourceRefinementNativeRow F₀ F₁ G hF h₁ :=
  ShortComplex.isoMk (Iso.refl _)
    (f.filteredRangeCokernelQuotientIso F₀ G (hF.trans h₁)).symm
    (f.filteredRangeCokernelQuotientIso F₁ G h₁).symm
    (by simp only [filteredRangeSourceRefinementNativeRow,
      filteredRangeSourceLayerInclusion, Iso.refl_hom, Category.id_comp])
    (f.filteredRangeSourceRefinementCokernelMap_inv_square F₀ F₁ G hF h₁)

/-- Source refinement gives the native short exact relative-layer sequence. -/
theorem filteredRangeSourceRefinementNativeRow_shortExact :
    (f.filteredRangeSourceRefinementNativeRow F₀ F₁ G hF h₁).ShortExact :=
  ShortComplex.shortExact_of_iso
    (f.filteredRangeSourceRefinementNativeRowIso F₀ F₁ G hF h₁)
    (f.filteredRangeSourceRefinementRow_shortExact F₀ F₁ G hF h₁)

/-- The actual relative-layer inclusion is a monomorphism. -/
theorem filteredRangeSourceLayerInclusion_mono :
    Mono (f.filteredRangeSourceLayerInclusion F₀ F₁ G hF h₁) :=
  (f.filteredRangeSourceRefinementNativeRow_shortExact F₀ F₁ G hF h₁).mono_f

/-- The actual source-refinement cokernel map is an epimorphism. -/
theorem filteredRangeSourceRefinementCokernelMap_epi :
    Epi (f.filteredRangeSourceRefinementCokernelMap F₀ F₁ G hF h₁) :=
  (f.filteredRangeSourceRefinementNativeRow_shortExact F₀ F₁ G hF h₁).epi_g

end LinearMap

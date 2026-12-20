/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeSourceRefinementExact
public import MathlibExt.Algebra.Homology.ShortComplex.RelativeSubmoduleQuotientSequenceNaturality

/-!
# Original squares between source-refinement exact rows

Two fixed source and target maps preserving both filtration stages give
maps of the two filtered images and their relative layer. The existing
relative quotient row map, conjugated by the constructed native cokernel
charts, gives a map of native short exact rows. Its second and third legs
are the original native cokernel square maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M N M' N' : Type uM}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
  [Module R M] [Module R N] [Module R M'] [Module R N']
  (f : M →ₗ[R] N) (f' : M' →ₗ[R] N')
  (F₀ F₁ : Submodule R M) (G : Submodule R N)
  (F₀' F₁' : Submodule R M') (G' : Submodule R N')
  (hF : F₀ ≤ F₁) (h₁ : F₁ ≤ G.comap f)
  (hF' : F₀' ≤ F₁') (h₁' : F₁' ≤ G'.comap f')
  (u : M →ₗ[R] M') (v : N →ₗ[R] N') (w : f'.comp u = v.comp f)
  (hu₀ : F₀ ≤ F₀'.comap u) (hu₁ : F₁ ≤ F₁'.comap u) (hv : G ≤ G'.comap v)

/-- The original commuting square at the lower source-filtration stage. -/
def sourceRefinementSquareZero : StrictnessSquare f F₀ G f' F₀' G' :=
  ⟨u, v, w, hu₀, hv⟩

/-- The original commuting square at the upper source-filtration stage. -/
def sourceRefinementSquareOne : StrictnessSquare f F₁ G f' F₁' G' :=
  ⟨u, v, w, hu₁, hv⟩

/-- Both source-filtration squares have the same original target-side range map. -/
theorem sourceRefinementSquare_rangeMap_eq :
    (f.sourceRefinementSquareZero f' F₀ G F₀' G' u v w hu₀ hv).filteredRangeMap =
      (f.sourceRefinementSquareOne f' F₁ G F₁' G' u v w hu₁ hv).filteredRangeMap := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  rfl

/-- The original range map preserves the upper filtered image as well as the lower one. -/
theorem sourceRefinementSquare_upper_image :
    (f.filteredRangeComparison F₁ G h₁).range ≤
      ((f'.filteredRangeComparison F₁' G' h₁').range).comap
        (f.sourceRefinementSquareZero f' F₀ G F₀' G' u v w hu₀ hv).filteredRangeMap := by
  rw [sourceRefinementSquare_rangeMap_eq]
  exact (f.sourceRefinementSquareOne f' F₁ G F₁' G' u v w hu₁ hv).
    filteredRangeMap_comparison_range h₁ h₁'

/-- The existing relative quotient layer map induced by the original range square. -/
def filteredRangeSourceLayerMap :
    f.filteredRangeSourceImageLayer F₀ F₁ G hF h₁ →ₗ[R]
      f'.filteredRangeSourceImageLayer F₀' F₁' G' hF' h₁' :=
  Submodule.relativeQuotientMap
    (f.sourceRefinementSquareZero f' F₀ G F₀' G' u v w hu₀ hv).filteredRangeMap
    ((f.sourceRefinementSquareZero f' F₀ G F₀' G' u v w hu₀ hv).
      filteredRangeMap_comparison_range (hF.trans h₁) (hF'.trans h₁'))
    (f.sourceRefinementSquare_upper_image f' F₀ F₁ G F₀' F₁' G'
      h₁ h₁' u v w hu₀ hu₁ hv)

/-- The canonical map of the two existing source-refinement quotient rows. -/
def filteredRangeSourceRefinementRowMap :
    f.filteredRangeSourceRefinementRow F₀ F₁ G hF h₁ ⟶
      f'.filteredRangeSourceRefinementRow F₀' F₁' G' hF' h₁' :=
  Submodule.relativeSubmoduleRowMap
    (f.filteredRangeSourceImage_le F₀ F₁ G hF h₁)
    (f'.filteredRangeSourceImage_le F₀' F₁' G' hF' h₁')
    (f.sourceRefinementSquareZero f' F₀ G F₀' G' u v w hu₀ hv).filteredRangeMap
    ((f.sourceRefinementSquareZero f' F₀ G F₀' G' u v w hu₀ hv).
      filteredRangeMap_comparison_range (hF.trans h₁) (hF'.trans h₁'))
    (f.sourceRefinementSquare_upper_image f' F₀ F₁ G F₀' F₁' G'
      h₁ h₁' u v w hu₀ hu₁ hv)

/-- The original source-refinement row map in the native cokernel coordinates. -/
def filteredRangeSourceRefinementNativeRowMap :
    f.filteredRangeSourceRefinementNativeRow F₀ F₁ G hF h₁ ⟶
      f'.filteredRangeSourceRefinementNativeRow F₀' F₁' G' hF' h₁' :=
  (f.filteredRangeSourceRefinementNativeRowIso F₀ F₁ G hF h₁).inv ≫
    f.filteredRangeSourceRefinementRowMap f' F₀ F₁ G F₀' F₁' G' hF h₁ hF' h₁'
      u v w hu₀ hu₁ hv ≫
    (f'.filteredRangeSourceRefinementNativeRowIso F₀' F₁' G' hF' h₁').hom

/-- The first native-row leg is the original map on the relative image layer. -/
theorem filteredRangeSourceRefinementNativeRowMap_τ₁ :
    (f.filteredRangeSourceRefinementNativeRowMap f' F₀ F₁ G F₀' F₁' G' hF h₁ hF' h₁'
      u v w hu₀ hu₁ hv).τ₁ =
      ModuleCat.ofHom (f.filteredRangeSourceLayerMap f' F₀ F₁ G F₀' F₁' G'
        hF h₁ hF' h₁' u v w hu₀ hu₁ hv) := by
  simp only [filteredRangeSourceRefinementNativeRowMap,
    filteredRangeSourceRefinementNativeRowIso, ShortComplex.isoMk,
    ShortComplex.comp_τ₁, Iso.refl_hom, Iso.refl_inv,
    Category.id_comp, Category.comp_id]
  rfl

/-- The lower native-row leg is the original lower-stage cokernel square map. -/
theorem filteredRangeSourceRefinementNativeRowMap_τ₂ :
    (f.filteredRangeSourceRefinementNativeRowMap f' F₀ F₁ G F₀' F₁' G' hF h₁ hF' h₁'
      u v w hu₀ hu₁ hv).τ₂ =
      (f.sourceRefinementSquareZero f' F₀ G F₀' G' u v w hu₀ hv).
        filteredRangeCokernelMap (hF.trans h₁) (hF'.trans h₁') := by
  apply (cancel_mono (f'.filteredRangeCokernelQuotientIso F₀' G' (hF'.trans h₁')).hom).1
  simp only [filteredRangeSourceRefinementNativeRowMap,
    filteredRangeSourceRefinementNativeRowIso, ShortComplex.isoMk,
    ShortComplex.comp_τ₂, Category.assoc, Iso.inv_hom_id_assoc]
  rw [filteredRangeCokernelQuotientIso_naturality]
  simp only [← Category.assoc, Iso.inv_hom_id_assoc]

end LinearMap

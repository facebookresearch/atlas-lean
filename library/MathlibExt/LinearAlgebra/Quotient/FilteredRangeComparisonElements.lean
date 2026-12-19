/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeComparisonMaps

/-!
# Original representatives of the filtered-range cokernel

The chosen native cokernel has representatives in `range f ∩ G`. A
representative vanishes precisely when it belongs to the original filtered
image. The canonical quotient chart, its inverse, and source-square maps
retain these actual representatives.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) (F : Submodule R M) (G : Submodule R N) (h : F ≤ G.comap f)

/-- Every chosen cokernel point has an original filtered-range representative. -/
theorem filteredRangeCokernel_exists_representative
    (z : f.filteredRangeCokernel F G h) :
    ∃ y : f.range ⊓ G,
      cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)) y = z := by
  exact (ModuleCat.epi_iff_surjective
    (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)))).mp inferInstance z

/-- A native cokernel representative vanishes exactly in the original filtered image. -/
theorem filteredRangeCokernel_π_eq_zero_iff (y : f.range ⊓ G) :
    cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)) y = 0 ↔
      (y : N) ∈ F.map f := by
  have he := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
    (ShortComplex.cokernelSequence_exact
      (ModuleCat.ofHom (f.filteredRangeComparison F G h)))
  change y ∈ (cokernel.π
    (ModuleCat.ofHom (f.filteredRangeComparison F G h))).hom.ker ↔ _
  rw [← he, f.filteredRangeComparison_range F G h]
  rfl

/-- Two representatives agree exactly when their difference is in the filtered image. -/
theorem filteredRangeCokernel_π_eq_iff (y z : f.range ⊓ G) :
    cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)) y =
        cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)) z ↔
      (y : N) - (z : N) ∈ F.map f := by
  simpa only [map_sub, sub_eq_zero] using
    f.filteredRangeCokernel_π_eq_zero_iff F G h (y - z)

/-- The native quotient chart takes an original point to its original quotient class. -/
theorem filteredRangeCokernelQuotientIso_apply_π (y : f.range ⊓ G) :
    (f.filteredRangeCokernelQuotientIso F G h).hom
        (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)) y) =
      (f.filteredRangeComparison F G h).range.mkQ y := by
  exact congrArg (fun t => t y) (f.filteredRangeCokernelQuotientIso_π F G h)

/-- The inverse chart retains every original quotient representative. -/
theorem filteredRangeCokernelQuotientIso_inv_apply_mk (y : f.range ⊓ G) :
    (f.filteredRangeCokernelQuotientIso F G h).inv
        ((f.filteredRangeComparison F G h).range.mkQ y) =
      cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)) y := by
  exact congrArg (fun t => t y)
    (ModuleCat.range_mkQ_cokernelIsoRangeQuotient_inv
      (ModuleCat.ofHom (f.filteredRangeComparison F G h)))

variable {M' N' : Type uM} [AddCommGroup M'] [AddCommGroup N']
  [Module R M'] [Module R N']
  {f' : M' →ₗ[R] N'} {F' : Submodule R M'} {G' : Submodule R N'}
  (S : StrictnessSquare f F G f' F' G') (h' : F' ≤ G'.comap f')

/-- The native square map transports the original target-side representative. -/
theorem filteredRangeCokernelMap_apply_π (y : f.range ⊓ G) :
    S.filteredRangeCokernelMap h h'
        (cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)) y) =
      cokernel.π (ModuleCat.ofHom (f'.filteredRangeComparison F' G' h'))
        (S.filteredRangeMap y) := by
  exact congrArg (fun t => t y) (S.filteredRangeCokernelMap_π h h')

/-- A square sends every original zero representative to a target zero representative. -/
theorem filteredRangeCokernelMap_zero_representative (y : f.range ⊓ G)
    (hy : (y : N) ∈ F.map f) :
    cokernel.π (ModuleCat.ofHom (f'.filteredRangeComparison F' G' h'))
        (S.filteredRangeMap y) = 0 := by
  rw [← f.filteredRangeCokernelMap_apply_π F G h S h' y,
    (f.filteredRangeCokernel_π_eq_zero_iff F G h y).mpr hy, map_zero]

end LinearMap

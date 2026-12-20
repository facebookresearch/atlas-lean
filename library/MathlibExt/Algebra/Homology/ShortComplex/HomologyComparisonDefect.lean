/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparison
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Kernel and cokernel defects of the homology comparison

For an additive functor, preservation of the actual cycles-to-homology cokernel
defines the comparison from mapped homology to homology of the mapped row.
Its native kernel and cokernel record the two defects. Every original row map
transports them through the existing comparison square. No preservation of
kernels is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.HomologyComparisonDefect

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- The native kernel records classes lost by the actual homology comparison. -/
abbrev kernelObj (S : ShortComplex C)
    [PreservesColimit (parallelPair S.toCycles 0) F] : D :=
  kernel (homologyCokernelComparison S F)

/-- The native cokernel records mapped-row classes outside the comparison image. -/
abbrev cokernelObj (S : ShortComplex C)
    [PreservesColimit (parallelPair S.toCycles 0) F] : D :=
  cokernel (homologyCokernelComparison S F)

variable {S T : ShortComplex C}
  [PreservesColimit (parallelPair S.toCycles 0) F]
  [PreservesColimit (parallelPair T.toCycles 0) F]

/-- The original row map induces the kernel map of its canonical comparison square. -/
def mapKernel (φ : S ⟶ T) : kernelObj F S ⟶ kernelObj F T :=
  kernel.map (homologyCokernelComparison S F) (homologyCokernelComparison T F)
    (F.map (homologyMap φ)) (homologyMap (F.mapShortComplex.map φ))
    (homologyCokernelComparison_naturality F φ).symm

/-- The original row map induces the cokernel map of the same comparison square. -/
def mapCokernel (φ : S ⟶ T) : cokernelObj F S ⟶ cokernelObj F T :=
  cokernel.map (homologyCokernelComparison S F) (homologyCokernelComparison T F)
    (F.map (homologyMap φ)) (homologyMap (F.mapShortComplex.map φ))
    (homologyCokernelComparison_naturality F φ).symm

/-- Kernel transport retains the original mapped homology map before inclusion. -/
@[reassoc (attr := simp)]
lemma mapKernel_ι (φ : S ⟶ T) :
    mapKernel F φ ≫ kernel.ι (homologyCokernelComparison T F) =
      kernel.ι (homologyCokernelComparison S F) ≫ F.map (homologyMap φ) := by
  dsimp only [mapKernel, kernel.map]
  rw [kernel.lift_ι]

/-- Cokernel transport retains homology of the original mapped row map after projection. -/
@[reassoc (attr := simp)]
lemma π_mapCokernel (φ : S ⟶ T) :
    cokernel.π (homologyCokernelComparison S F) ≫ mapCokernel F φ =
      homologyMap (F.mapShortComplex.map φ) ≫
        cokernel.π (homologyCokernelComparison T F) := by
  dsimp only [mapCokernel, cokernel.map]
  rw [cokernel.π_desc]

/-- The identity row map induces the identity on the kernel defect. -/
@[simp]
lemma mapKernel_id : mapKernel F (𝟙 S) = 𝟙 (kernelObj F S) := by
  apply (cancel_mono (kernel.ι (homologyCokernelComparison S F))).1
  simp only [mapKernel_ι, homologyMap_id, Functor.map_id, Category.comp_id, Category.id_comp]

/-- The identity row map induces the identity on the cokernel defect. -/
@[simp]
lemma mapCokernel_id : mapCokernel F (𝟙 S) = 𝟙 (cokernelObj F S) := by
  apply (cancel_epi (cokernel.π (homologyCokernelComparison S F))).1
  simp only [π_mapCokernel, Functor.map_id, homologyMap_id, Category.comp_id, Category.id_comp]

/-- A zero row map induces a zero kernel-defect map. -/
@[simp]
lemma mapKernel_zero : mapKernel F (0 : S ⟶ T) = 0 := by
  apply (cancel_mono (kernel.ι (homologyCokernelComparison T F))).1
  simp only [mapKernel_ι, homologyMap_zero, Functor.map_zero, comp_zero, zero_comp]

/-- A zero row map induces a zero cokernel-defect map. -/
@[simp]
lemma mapCokernel_zero : mapCokernel F (0 : S ⟶ T) = 0 := by
  have hz : F.mapShortComplex.map (0 : S ⟶ T) = 0 := by
    apply ShortComplex.hom_ext
    · change F.map (0 : S.X₁ ⟶ T.X₁) = 0
      simp
    · change F.map (0 : S.X₂ ⟶ T.X₂) = 0
      simp
    · change F.map (0 : S.X₃ ⟶ T.X₃) = 0
      simp
  apply (cancel_epi (cokernel.π (homologyCokernelComparison S F))).1
  simp only [π_mapCokernel, hz, homologyMap_zero, comp_zero, zero_comp]

variable {U : ShortComplex C} [PreservesColimit (parallelPair U.toCycles 0) F]

/-- Kernel-defect transport follows composition of the original row maps. -/
@[reassoc]
lemma mapKernel_comp (φ : S ⟶ T) (ρ : T ⟶ U) :
    mapKernel F (φ ≫ ρ) = mapKernel F φ ≫ mapKernel F ρ := by
  apply (cancel_mono (kernel.ι (homologyCokernelComparison U F))).1
  simp only [Category.assoc, mapKernel_ι, mapKernel_ι_assoc, homologyMap_comp,
    Functor.map_comp]

/-- Cokernel-defect transport follows composition of the original row maps. -/
@[reassoc]
lemma mapCokernel_comp (φ : S ⟶ T) (ρ : T ⟶ U) :
    mapCokernel F (φ ≫ ρ) = mapCokernel F φ ≫ mapCokernel F ρ := by
  apply (cancel_epi (cokernel.π (homologyCokernelComparison S F))).1
  simp only [Category.assoc, π_mapCokernel, π_mapCokernel_assoc, Functor.map_comp,
    homologyMap_comp]

end CategoryTheory.ShortComplex.HomologyComparisonDefect

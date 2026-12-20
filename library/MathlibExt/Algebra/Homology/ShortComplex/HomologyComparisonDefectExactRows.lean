/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefectMixed
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Canonical exact rows of a homology comparison

The native kernel and cokernel sequences of the actual comparison are exact.
Original row maps and coefficient transformations act on all three terms.
The first row has a monic inclusion and the second an epic projection, without
assuming that the comparison itself is monic, epic or invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.HomologyComparisonDefect

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] (S : ShortComplex C)
  [PreservesColimit (parallelPair S.toCycles 0) F]

/-- The kernel defect and comparison form the native kernel sequence. -/
abbrev kernelRow : ShortComplex D :=
  ShortComplex.kernelSequence (homologyCokernelComparison S F)

/-- The comparison and cokernel defect form the native cokernel sequence. -/
abbrev cokernelRow : ShortComplex D :=
  ShortComplex.cokernelSequence (homologyCokernelComparison S F)

/-- The kernel-defect row is exact by the actual kernel universal property. -/
lemma kernelRow_exact : (kernelRow F S).Exact :=
  ShortComplex.kernelSequence_exact (homologyCokernelComparison S F)

/-- The cokernel-defect row is exact by the actual cokernel universal property. -/
lemma cokernelRow_exact : (cokernelRow F S).Exact :=
  ShortComplex.cokernelSequence_exact (homologyCokernelComparison S F)

/-- The kernel row starts with the native monic kernel inclusion. -/
instance kernelRow_mono : Mono (kernelRow F S).f :=
  inferInstanceAs (Mono (kernel.ι (homologyCokernelComparison S F)))

/-- The cokernel row ends with the native epic cokernel projection. -/
instance cokernelRow_epi : Epi (cokernelRow F S).g :=
  inferInstanceAs (Epi (cokernel.π (homologyCokernelComparison S F)))

variable {S} {T : ShortComplex C}
  [PreservesColimit (parallelPair T.toCycles 0) F]

/-- Every original row morphism gives a diagram between the exact kernel-defect rows. -/
def kernelRowMap (φ : S ⟶ T) : kernelRow F S ⟶ kernelRow F T where
  τ₁ := mapKernel F φ
  τ₂ := F.map (homologyMap φ)
  τ₃ := homologyMap (F.mapShortComplex.map φ)
  comm₁₂ := mapKernel_ι F φ
  comm₂₃ := homologyCokernelComparison_naturality F φ

/-- It also gives a diagram between the exact cokernel-defect rows. -/
def cokernelRowMap (φ : S ⟶ T) : cokernelRow F S ⟶ cokernelRow F T where
  τ₁ := F.map (homologyMap φ)
  τ₂ := homologyMap (F.mapShortComplex.map φ)
  τ₃ := mapCokernel F φ
  comm₁₂ := homologyCokernelComparison_naturality F φ
  comm₂₃ := (π_mapCokernel F φ).symm

/-- The exact kernel-row diagram preserves the identity row morphism. -/
@[simp]
lemma kernelRowMap_id : kernelRowMap F (𝟙 S) = 𝟙 (kernelRow F S) := by
  apply ShortComplex.hom_ext
  · change mapKernel F (𝟙 S) = 𝟙 (kernelObj F S)
    exact mapKernel_id F
  · change F.map (homologyMap (𝟙 S)) = 𝟙 (F.obj S.homology)
    rw [homologyMap_id, Functor.map_id]
  · change homologyMap (F.mapShortComplex.map (𝟙 S)) = 𝟙 (S.map F).homology
    rw [Functor.map_id, homologyMap_id]

/-- The exact cokernel-row diagram preserves the identity row morphism. -/
@[simp]
lemma cokernelRowMap_id : cokernelRowMap F (𝟙 S) = 𝟙 (cokernelRow F S) := by
  apply ShortComplex.hom_ext
  · change F.map (homologyMap (𝟙 S)) = 𝟙 (F.obj S.homology)
    rw [homologyMap_id, Functor.map_id]
  · change homologyMap (F.mapShortComplex.map (𝟙 S)) = 𝟙 (S.map F).homology
    rw [Functor.map_id, homologyMap_id]
  · change mapCokernel F (𝟙 S) = 𝟙 (cokernelObj F S)
    exact mapCokernel_id F

variable {U : ShortComplex C} [PreservesColimit (parallelPair U.toCycles 0) F]

/-- Original row composition is retained by all three kernel-row components. -/
lemma kernelRowMap_comp (φ : S ⟶ T) (ρ : T ⟶ U) :
    kernelRowMap F (φ ≫ ρ) = kernelRowMap F φ ≫ kernelRowMap F ρ := by
  apply ShortComplex.hom_ext
  · exact mapKernel_comp F φ ρ
  · change F.map (homologyMap (φ ≫ ρ)) = F.map (homologyMap φ) ≫ F.map (homologyMap ρ)
    rw [homologyMap_comp, Functor.map_comp]
  · change homologyMap (F.mapShortComplex.map (φ ≫ ρ)) =
      homologyMap (F.mapShortComplex.map φ) ≫ homologyMap (F.mapShortComplex.map ρ)
    rw [Functor.map_comp, homologyMap_comp]

/-- Original row composition is retained by all three cokernel-row components. -/
lemma cokernelRowMap_comp (φ : S ⟶ T) (ρ : T ⟶ U) :
    cokernelRowMap F (φ ≫ ρ) = cokernelRowMap F φ ≫ cokernelRowMap F ρ := by
  apply ShortComplex.hom_ext
  · change F.map (homologyMap (φ ≫ ρ)) = F.map (homologyMap φ) ≫ F.map (homologyMap ρ)
    rw [homologyMap_comp, Functor.map_comp]
  · change homologyMap (F.mapShortComplex.map (φ ≫ ρ)) =
      homologyMap (F.mapShortComplex.map φ) ≫ homologyMap (F.mapShortComplex.map ρ)
    rw [Functor.map_comp, homologyMap_comp]
  · exact mapCokernel_comp F φ ρ

end CategoryTheory.ShortComplex.HomologyComparisonDefect

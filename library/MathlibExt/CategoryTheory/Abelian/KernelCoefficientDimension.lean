/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.CoefficientSequence
public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.IdentityDimension
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Ordinary dimension one for kernel coefficients

The kernel of a natural endomorphism of the identity is an additive
coefficient functor. If that endomorphism is epic on injective objects,
its kernel sequence is an actual coefficient short exact sequence on
injectives. The mapped-resolution homology sequence then gives ordinary
cohomological dimension at most one, without assuming a derived outcome.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Category Limits
open CategoryTheory.Functor.OrdinaryRightDerivedDimension

universe u v

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
  (η : 𝟭 C ⟶ 𝟭 C)

/-- The actual kernel of the natural identity endomorphism, as a coefficient functor. -/
abbrev kernelCoefficient : C ⥤ C := kernel η

/-- The native kernel-inclusion naturality makes the kernel coefficient additive. -/
instance kernelCoefficient_additive : (kernelCoefficient η).Additive where
  map_add {X Y} f g := by
    let κ := kernel.ι η
    apply (cancel_mono (κ.app Y)).1
    simp only [Preadditive.add_comp, κ.naturality, Functor.id_map, Preadditive.comp_add]

/-- Evaluation preserves the actual kernel sequence and its middle exactness. -/
lemma kernelCoefficient_sequence_exact (X : C) :
    (coefficientObjectSequence (ShortComplex.kernelSequence η) X).Exact := by
  let E := (CategoryTheory.evaluation C C).obj X
  change ((ShortComplex.kernelSequence η).map E).Exact
  exact (ShortComplex.kernelSequence_exact η).map_of_mono_of_preservesKernel E
    inferInstance inferInstance

/-- The natural kernel sequence evaluated on an injective object is
short exact when the actual endomorphism component is epic. -/
lemma kernelCoefficient_sequence_shortExact
    (hη : ∀ X : C, Injective X → Epi (η.app X))
    (X : C) (hX : Injective X) :
    (coefficientObjectSequence (ShortComplex.kernelSequence η) X).ShortExact := by
  let E := (CategoryTheory.evaluation C C).obj X
  have h : ((ShortComplex.kernelSequence η).map E).Exact :=
    kernelCoefficient_sequence_exact η X
  change ((ShortComplex.kernelSequence η).map E).ShortExact
  exact { exact := h, mono_f := inferInstance, epi_g := hη X hX }

variable [HasInjectiveResolutions C]

/-- An identity endomorphism epic on injectives has a kernel coefficient
of ordinary right-derived dimension at most one. -/
lemma kernelCoefficient_hasOrdinaryRightDerivedDimensionLE_one
    (hη : ∀ X : C, Injective X → Epi (η.app X)) :
    (kernelCoefficient η).HasOrdinaryRightDerivedDimensionLE 1 := by
  have h := dimensionLE_first_of_coefficientSequence (ShortComplex.kernelSequence η)
    (kernelCoefficient_sequence_shortExact η hη)
    (identity_hasOrdinaryRightDerivedDimensionLE_zero (C := C))
    (identity_hasOrdinaryRightDerivedDimensionLE_zero (C := C))
  simpa using h

end CategoryTheory.Functor

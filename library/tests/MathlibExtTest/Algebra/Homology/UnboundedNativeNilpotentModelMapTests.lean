/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExtTest.Algebra.Homology.NoncommutingUnboundedNativeModelHomology

/-!
# Noninvertible native homology maps of the unbounded nonflat model

Every square-zero original retained operator gives a square-zero native homology
map of its actual full cochain operator after the nonflat tensor coefficient.
The original nonzero tensor class rules out monomorphism, epimorphism and
invertibility of that map in every integer degree.

The two concrete integral matrix operators satisfy the premise by their actual
coordinate calculation. These tests concern native homology of genuine cochain
maps, rather than arbitrary chosen class actions or a desired image-homology Iso.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.UnboundedSplitContractingIntegerBlock

open CategoryTheory CategoryTheory.Category HomologicalComplex

private theorem tensor_full_identity_ne_zero (i : ℤ) :
    (𝟙 (((F.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i) :
      ((F.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i ⟶
        ((F.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i) ≠ 0 := by
  intro h
  have hh := ConcreteCategory.congr_hom h (tensorFullUnit i firstTensorCoordinate)
  exact tensorFullUnit_first_ne_zero i (by simpa using hh)

/-- A square-zero original retained operator gives a square-zero native tensor
homology map of its actual unbounded full cochain operator. The original
nilpotence is the only operator premise; tensor exactness and a proposed
homology-class action are not assumed. -/
theorem tensor_native_operator_squared (i : ℤ) (a : retainedModule ⟶ retainedModule)
    (ha : a ≫ a = 0) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap a)) i ≫
      homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap a)) i = 0 := by
  rw [tensor_full_operator_homology_comp, ha, fullOperatorMap_zero,
    Functor.map_zero, homologyMap_zero]

/-- The native tensor-image homology map of an original square-zero retained
operator is not monic in any integer degree. Monic cancellation would make the
identity zero, contradicting the actual nonzero model class; no nonzero-object
hypothesis or coefficient-reflection assumption is supplied. -/
theorem tensor_native_nilpotent_not_mono (i : ℤ) (a : retainedModule ⟶ retainedModule)
    (ha : a ≫ a = 0) :
    ¬ Mono (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap a)) i) := by
  intro hm
  let u := homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap a)) i
  letI : Mono u := hm
  have hu : u = 0 := by
    apply (cancel_mono u).1
    simpa only [Limits.zero_comp] using tensor_native_operator_squared i a ha
  apply tensor_full_identity_ne_zero i
  apply (cancel_mono u).1
  simp only [id_comp, Limits.zero_comp, hu]

/-- The same actual square-zero native tensor homology map is not epic.
Epic cancellation and the original nonzero tensor model class yield the
obstruction at every unbounded integer degree, without assuming exact tensor
transport or an invertible original retained operator. -/
theorem tensor_native_nilpotent_not_epi (i : ℤ) (a : retainedModule ⟶ retainedModule)
    (ha : a ≫ a = 0) :
    ¬ Epi (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap a)) i) := by
  intro he
  let u := homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap a)) i
  letI : Epi u := he
  have hu : u = 0 := by
    apply (cancel_epi u).1
    simpa only [Limits.comp_zero] using tensor_native_operator_squared i a ha
  apply tensor_full_identity_ne_zero i
  apply (cancel_epi u).1
  simp only [comp_id, Limits.comp_zero, hu]

/-- Both concrete integral nilpotent coordinate operators yield noninvertible
native tensor-image homology maps in every integer degree. Their original
coordinate square-zero laws and the actual unbounded model class prove this;
no expected-Iso or nonflat-preservation shortcut is used. -/
theorem tensor_native_coordinate_maps_not_isIso (i : ℤ) :
    ¬ IsIso (homologyMap
      ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap upperOperator)) i) ∧
    ¬ IsIso (homologyMap
      ((F.mapHomologicalComplex (.up ℤ)).map (fullOperatorMap lowerOperator)) i) := by
  constructor
  · intro h
    letI := h
    exact tensor_native_nilpotent_not_mono i upperOperator coordinate_square_zero.1 inferInstance
  · intro h
    letI := h
    exact tensor_native_nilpotent_not_mono i lowerOperator coordinate_square_zero.2 inferInstance

end MathlibExtTest.UnboundedSplitContractingIntegerBlock

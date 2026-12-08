/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
public import Lean.Elab.Tactic.Omega

/-!
# Structural cohomological amplitude

Amplitude [e,d] means that an input ≥a has image ≥a+e and an input ≤b
has image ≤b+d. These are structural bounds on actual objects, without
a window-comparison or convergence assumption. Identity, shifts,
composition, weaker bounds and natural isomorphisms retain these bounds.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC wC uD vD wD uE vE wE

namespace DerivedCategory

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]

/-- Structural amplitude bounds, expressed only through the canonical t-structure. -/
class StructuralAmplitude (T : DerivedCategory C ⥤ DerivedCategory D) (e d : ℤ) : Prop where
  isGE_obj (K : DerivedCategory C) (a : ℤ) [K.IsGE a] : (T.obj K).IsGE (a + e)
  isLE_obj (K : DerivedCategory C) (b : ℤ) [K.IsLE b] : (T.obj K).IsLE (b + d)

instance structuralAmplitude_id : StructuralAmplitude (𝟭 (DerivedCategory C)) 0 0 where
  isGE_obj K a := by simpa using (inferInstance : K.IsGE a)
  isLE_obj K b := by simpa using (inferInstance : K.IsLE b)

/-- A cohomological shift by s has amplitude [-s,-s]. -/
instance structuralAmplitude_shift (s : ℤ) :
    StructuralAmplitude (shiftFunctor (DerivedCategory C) s) (-s) (-s) where
  isGE_obj K a := TStructure.t.isGE_shift K a s (a + -s) (by omega)
  isLE_obj K b := TStructure.t.isLE_shift K b s (b + -s) (by omega)

variable (T : DerivedCategory C ⥤ DerivedCategory D) (e d : ℤ) [StructuralAmplitude T e d]

/-- A larger interval of bounds remains a valid structural amplitude. -/
theorem StructuralAmplitude.weaken (e' d' : ℤ) (he : e' ≤ e) (hd : d ≤ d') :
    StructuralAmplitude T e' d' where
  isGE_obj K a := by
    intro hK
    haveI : K.IsGE a := hK
    haveI := StructuralAmplitude.isGE_obj (T := T) (e := e) (d := d) K a
    exact TStructure.t.isGE_of_ge (T.obj K) (a + e') (a + e) (by omega)
  isLE_obj K b := by
    intro hK
    haveI : K.IsLE b := hK
    haveI := StructuralAmplitude.isLE_obj (T := T) (e := e) (d := d) K b
    exact TStructure.t.isLE_of_le (T.obj K) (b + d) (b + d') (by omega)

/-- An actual natural isomorphism transports the structural bounds. -/
theorem StructuralAmplitude.of_natIso
    {U : DerivedCategory C ⥤ DerivedCategory D} (α : T ≅ U) : StructuralAmplitude U e d where
  isGE_obj K a := by
    intro hK
    haveI : K.IsGE a := hK
    haveI := StructuralAmplitude.isGE_obj (T := T) (e := e) (d := d) K a
    exact TStructure.t.isGE_of_iso (α.app K) (a + e)
  isLE_obj K b := by
    intro hK
    haveI : K.IsLE b := hK
    haveI := StructuralAmplitude.isLE_obj (T := T) (e := e) (d := d) K b
    exact TStructure.t.isLE_of_iso (α.app K) (b + d)

variable {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  (U : DerivedCategory D ⥤ DerivedCategory E) (e' d' : ℤ) [StructuralAmplitude U e' d']

/-- Actual composition adds the lower and upper structural bounds. -/
instance structuralAmplitude_comp : StructuralAmplitude (T ⋙ U) (e + e') (d + d') where
  isGE_obj K a := by
    intro hK
    haveI : K.IsGE a := hK
    haveI := StructuralAmplitude.isGE_obj (T := T) (e := e) (d := d) K a
    have h := StructuralAmplitude.isGE_obj (T := U) (e := e') (d := d') (T.obj K) (a + e)
    simpa only [Functor.comp_obj, add_assoc] using h
  isLE_obj K b := by
    intro hK
    haveI : K.IsLE b := hK
    haveI := StructuralAmplitude.isLE_obj (T := T) (e := e) (d := d) K b
    have h := StructuralAmplitude.isLE_obj (T := U) (e := e') (d := d') (T.obj K) (b + d)
    simpa only [Functor.comp_obj, add_assoc] using h

end DerivedCategory

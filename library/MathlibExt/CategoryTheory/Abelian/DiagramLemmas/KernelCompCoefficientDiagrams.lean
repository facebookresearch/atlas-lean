/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCompCoefficients
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCompFunctoriality
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Whiskering

/-!
# Original kernel-composition diagrams and coefficient comparisons

Two natural transformations between three original diagrams give a diagram of
native kernel-composition rows. Its maps retain the original component squares.
Preservation of the three specified kernels at each object gives a natural
isomorphism from the mapped row diagram to the row diagram of the coefficient
images.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uA vA uC vC uD vD

namespace CategoryTheory

open Limits

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  (X Y Z : A ⥤ C) (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Original composable diagram maps give the native kernel-composition row functor. -/
def kernelCompDiagram : A ⥤ ShortComplex C where
  obj a := kernelCompShortComplex (f.app a) (g.app a)
  map {a b} h := kernelCompShortComplexMap (X.map h) (Y.map h) (Z.map h)
    (f.naturality h).symm (g.naturality h).symm
  map_id a := by
    simp only [X.map_id, Y.map_id, Z.map_id]
    exact kernelCompShortComplexMap_id (f.app a) (g.app a)
  map_comp {a b c} h k := by
    simp only [X.map_comp, Y.map_comp, Z.map_comp]
    exact (kernelCompShortComplexMap_comp
      (X.map h) (Y.map h) (Z.map h) (X.map k) (Y.map k) (Z.map k)
      (f.naturality h).symm (g.naturality h).symm
      (f.naturality k).symm (g.naturality k).symm).symm

/-- The diagram object is the native kernel row of the original two component maps. -/
@[simp]
lemma kernelCompDiagram_obj (a : A) :
    (kernelCompDiagram X Y Z f g).obj a = kernelCompShortComplex (f.app a) (g.app a) := rfl

/-- Diagram arrows use the original three maps and the original naturality squares. -/
@[simp]
lemma kernelCompDiagram_map {a b : A} (h : a ⟶ b) :
    (kernelCompDiagram X Y Z f g).map h =
      kernelCompShortComplexMap (X.map h) (Y.map h) (Z.map h)
        (f.naturality h).symm (g.naturality h).symm := rfl

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  [∀ a, PreservesLimit (parallelPair (f.app a) 0) F]
  [∀ a, PreservesLimit (parallelPair (g.app a) 0) F]
  [∀ a, PreservesLimit (parallelPair (f.app a ≫ g.app a) 0) F]

/-- The original pointwise kernel comparisons form a coefficient natural isomorphism. -/
def kernelCompCoefficientNatIso :
    kernelCompDiagram X Y Z f g ⋙ F.mapShortComplex ≅
      kernelCompDiagram (X ⋙ F) (Y ⋙ F) (Z ⋙ F)
        (Functor.whiskerRight f F) (Functor.whiskerRight g F) :=
  NatIso.ofComponents (fun a => kernelCompCoefficientIso F (f.app a) (g.app a)) (by
    intro a b h
    exact kernelCompCoefficientIso_naturality F (f.app a) (g.app a) (f.app b) (g.app b)
      (X.map h) (Y.map h) (Z.map h) (f.naturality h).symm (g.naturality h).symm)

/-- The coefficient natural comparison has the original pointwise row comparison. -/
@[simp]
lemma kernelCompCoefficientNatIso_hom_app (a : A) :
    (kernelCompCoefficientNatIso X Y Z f g F).hom.app a =
      (kernelCompCoefficientIso F (f.app a) (g.app a)).hom := rfl

/-- First component of the diagram comparison is the native comparison for the first kernel. -/
@[simp]
lemma kernelCompCoefficientNatIso_hom_app_τ₁ (a : A) :
    ((kernelCompCoefficientNatIso X Y Z f g F).hom.app a).τ₁ =
      (PreservesKernel.iso F (f.app a)).hom := rfl

/-- Middle component of the diagram comparison includes the original composition transport. -/
@[simp]
lemma kernelCompCoefficientNatIso_hom_app_τ₂ (a : A) :
    ((kernelCompCoefficientNatIso X Y Z f g F).hom.app a).τ₂ =
      (kernelCompCoefficientMiddleIso F (f.app a) (g.app a)).hom := rfl

/-- Third component of the diagram comparison is the native comparison for the second kernel. -/
@[simp]
lemma kernelCompCoefficientNatIso_hom_app_τ₃ (a : A) :
    ((kernelCompCoefficientNatIso X Y Z f g F).hom.app a).τ₃ =
      (PreservesKernel.iso F (g.app a)).hom := rfl

end Coefficients

end CategoryTheory

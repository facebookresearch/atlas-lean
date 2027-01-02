/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelCompDiagram
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelCompCoefficients
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Whiskering

/-!
# Coefficient natural isomorphisms of original native six-term diagrams

The original native sequence diagram is postcomposed by the actual coefficient
functor. Specific kernel/cokernel preservation at each object and the intrinsic
connecting-map sign condition give a natural isomorphism to the native sequence
diagram of the original coefficient images. The indexing category is arbitrary.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uA vA uC vC uD vD

namespace CategoryTheory

open Limits

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  (X Y Z : A ⥤ C) (f : X ⟶ Y) (g : Y ⟶ Z)
  {D : Type uD} [Category.{vD} D] (F : C ⥤ D)

/-- Postcompose the actual original native sequence diagram using native whiskering. -/
def kernelCokernelCompMappedDiagram : A ⥤ ComposableArrows D 5 where
  obj a := (kernelCokernelCompDiagram X Y Z f g).obj a ⋙ F
  map {a b} h := Functor.whiskerRight ((kernelCokernelCompDiagram X Y Z f g).map h) F
  map_id a := by
    rw [(kernelCokernelCompDiagram X Y Z f g).map_id]
    apply NatTrans.ext
    funext i
    exact F.map_id _
  map_comp {a b c} h k := by
    rw [(kernelCokernelCompDiagram X Y Z f g).map_comp]
    apply NatTrans.ext
    funext i
    exact F.map_comp _ _

/-- The mapped diagram object is the original actual sequence postcomposed with coefficients. -/
@[simp]
lemma kernelCokernelCompMappedDiagram_obj (a : A) :
    (kernelCokernelCompMappedDiagram X Y Z f g F).obj a =
      kernelCokernelCompSequence (f.app a) (g.app a) ⋙ F := rfl

/-- The mapped diagram arrow is native whiskering of the original full sequence map. -/
@[simp]
lemma kernelCokernelCompMappedDiagram_map {a b : A} (h : a ⟶ b) :
    (kernelCokernelCompMappedDiagram X Y Z f g F).map h =
      Functor.whiskerRight
        (kernelCokernelCompSequenceMap (X.map h) (Y.map h) (Z.map h)
          (f.naturality h).symm (g.naturality h).symm) F := rfl

section Comparisons

variable [Abelian D] [F.PreservesZeroMorphisms]
  [∀ a, PreservesLimit (parallelPair (f.app a) 0) F]
  [∀ a, PreservesLimit (parallelPair (g.app a) 0) F]
  [∀ a, PreservesLimit (parallelPair (f.app a ≫ g.app a) 0) F]
  [∀ a, PreservesColimit (parallelPair (f.app a) 0) F]
  [∀ a, PreservesColimit (parallelPair (g.app a) 0) F]
  [∀ a, PreservesColimit (parallelPair (f.app a ≫ g.app a) 0) F]

/-- Pointwise native comparisons give the entire coefficient natural isomorphism. -/
def kernelCokernelCompCoefficientNatIso
    (hneg : ∀ a, F.map (-kernelCokernelCompObstruction (f.app a) (g.app a)) =
      -F.map (kernelCokernelCompObstruction (f.app a) (g.app a))) :
    kernelCokernelCompMappedDiagram X Y Z f g F ≅
      kernelCokernelCompDiagram (X ⋙ F) (Y ⋙ F) (Z ⋙ F)
        (Functor.whiskerRight f F) (Functor.whiskerRight g F) :=
  NatIso.ofComponents
    (fun a => kernelCokernelCompCoefficientIso F (f.app a) (g.app a) (hneg a)) (by
      intro a b h
      exact kernelCokernelCompCoefficientIso_naturality F
        (f.app a) (g.app a) (f.app b) (g.app b) (hneg a) (hneg b)
        (X.map h) (Y.map h) (Z.map h) (f.naturality h).symm (g.naturality h).symm)

/-- Each component of the natural comparison is the original native six-term coefficient iso. -/
@[simp]
lemma kernelCokernelCompCoefficientNatIso_hom_app
    (hneg : ∀ a, F.map (-kernelCokernelCompObstruction (f.app a) (g.app a)) =
      -F.map (kernelCokernelCompObstruction (f.app a) (g.app a))) (a : A) :
    (kernelCokernelCompCoefficientNatIso X Y Z f g F hneg).hom.app a =
      (kernelCokernelCompCoefficientIso F (f.app a) (g.app a) (hneg a)).hom := rfl

/-- Additivity supplies the connecting-map sign condition for every original diagram object. -/
def kernelCokernelCompCoefficientNatIsoOfAdditive [F.Additive] :
    kernelCokernelCompMappedDiagram X Y Z f g F ≅
      kernelCokernelCompDiagram (X ⋙ F) (Y ⋙ F) (Z ⋙ F)
        (Functor.whiskerRight f F) (Functor.whiskerRight g F) :=
  kernelCokernelCompCoefficientNatIso X Y Z f g F (by intro a; simp only [Functor.map_neg])

/-- Zero original obstruction at each object supplies the condition using zero preservation. -/
def kernelCokernelCompCoefficientNatIsoOfObstructionZero
    (h : ∀ a, kernelCokernelCompObstruction (f.app a) (g.app a) = 0) :
    kernelCokernelCompMappedDiagram X Y Z f g F ≅
      kernelCokernelCompDiagram (X ⋙ F) (Y ⋙ F) (Z ⋙ F)
        (Functor.whiskerRight f F) (Functor.whiskerRight g F) :=
  kernelCokernelCompCoefficientNatIso X Y Z f g F
    (by intro a; rw [h a, neg_zero, F.map_zero, neg_zero])

end Comparisons

end CategoryTheory

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PresentationObstructionRowMaps

/-!
# Exact presentation-obstruction rows over arbitrary diagrams

A natural transformation of target diagrams gives a functor of complete exact
Hom rows. Its obstruction components are natural even when projective stage
lifts are chosen only object by object. An actual natural stage lift gives the
same section, and changing the stage lift does not change any class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vD uD vJ uJ

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {J : Type uJ} [Category.{vJ} J]
  (S : ShortComplex D) [Projective S.X₂] (hS : S.ShortExact)
  (U V : J ⥤ D) (B : U ⟶ V)

/-- The target diagram gives a functor of complete exact presentation-obstruction rows. -/
def presentationLiftObstructionDiagram : J ⥤ ShortComplex (ModuleCat.{vD} ℤ) where
  obj j := S.presentationLiftObstructionRow (B.app j) hS
  map f := S.presentationLiftObstructionRowMap (B.app _) (B.app _)
    (U.map f) (V.map f) (B.naturality f).symm hS
  map_id j := by
    simpa only [Functor.map_id] using S.presentationLiftObstructionRowMap_id (B.app j) hS
  map_comp f g := by
    simpa only [Functor.map_comp] using S.presentationLiftObstructionRowMap_comp
      (B.app _) (B.app _) (U.map f) (V.map f) (B.naturality f).symm hS
      (B.app _) (U.map g) (V.map g) (B.naturality g).symm

/-- Every object of the diagram is exact by the original short-exact presentation. -/
theorem presentationLiftObstructionDiagram_exact (j : J) :
    ((S.presentationLiftObstructionDiagram hS U V B).obj j).Exact :=
  S.presentationLiftObstructionRow_exact (B.app j) hS

/-- The complete projective obstruction is natural without compatible choices of stage lifts. -/
theorem presentationProjectiveObstruction_diagram_naturality
    (y : (Functor.const J).obj S.X₃ ⟶ V)
    (hy : ∀ j, y.app j ≫ cokernel.π (B.app j) = 0)
    {i j : J} (f : i ⟶ j) :
    ((S.presentationLiftObstructionDiagram hS U V B).map f).τ₃
        (S.projectivePresentationObstruction (B.app i) (y.app i) (hy i)) =
      S.projectivePresentationObstruction (B.app j) (y.app j) (hy j) := by
  have hn : y.app i ≫ V.map f = y.app j := by
    have h := y.naturality f
    change 𝟙 S.X₃ ≫ y.app j = y.app i ≫ V.map f at h
    simpa only [Category.id_comp] using h.symm
  have h := S.projectivePresentationObstruction_naturality (B.app i) (B.app j)
    (U.map f) (V.map f) (B.naturality f).symm ⟨y.app i, hy i⟩
  change S.presentationObstructionPushforward (B.app i) (B.app j)
      (U.map f) (V.map f) (B.naturality f).symm
        (S.projectivePresentationObstruction (B.app i) (y.app i) (hy i)) = _
  simpa only [presentationLiftDomainMap_val, hn] using h

/-- A natural stage lift computes a natural section of the complete obstruction diagram. -/
theorem presentationObstructionClass_diagram_naturality
    (y : (Functor.const J).obj S.X₃ ⟶ V)
    (z : (Functor.const J).obj S.X₂ ⟶ U)
    (hz : ∀ j, z.app j ≫ B.app j = S.g ≫ y.app j)
    {i j : J} (f : i ⟶ j) :
    ((S.presentationLiftObstructionDiagram hS U V B).map f).τ₃
        (S.presentationObstructionClass (B.app i) (y.app i) (z.app i) (hz i)) =
      S.presentationObstructionClass (B.app j) (y.app j) (z.app j) (hz j) := by
  have hn : y.app i ≫ V.map f = y.app j := by
    have h := y.naturality f
    change 𝟙 S.X₃ ≫ y.app j = y.app i ≫ V.map f at h
    simpa only [Category.id_comp] using h.symm
  have hm : z.app i ≫ U.map f = z.app j := by
    have h := z.naturality f
    change 𝟙 S.X₂ ≫ z.app j = z.app i ≫ U.map f at h
    simpa only [Category.id_comp] using h.symm
  change S.presentationObstructionPushforward (B.app i) (B.app j)
    (U.map f) (V.map f) (B.naturality f).symm
      (S.presentationObstructionClass (B.app i) (y.app i) (z.app i) (hz i)) = _
  simpa only [hn, hm] using S.presentationObstructionPushforward_class
    (B.app i) (B.app j) (U.map f) (V.map f) (B.naturality f).symm
      (y.app i) (z.app i) (hz i)


end CategoryTheory.ShortComplex

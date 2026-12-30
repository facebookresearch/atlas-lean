/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFunctorComparison
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Functor and coefficient naturality of sequential lim¹

The existing sequential lim¹ is the cokernel of the actual signed tower
difference. Its coefficient comparison is natural in tower maps and
coefficient transformations. Preservation of the countable product earns
an isomorphism of the two functors, without setting lim¹ to zero or
assuming an inverse-limit outcome. The tensor applications supply the
preservation hypotheses from actual finite-projective coefficients.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory Opposite

universe uC vC uD vD

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
  {A B : ℕᵒᵖ ⥤ C}

/-- The canonical lim¹ coefficient comparison preserves actual maps of
towers, through their original product and cokernel maps. -/
@[reassoc]
theorem sequentialLimOneComparison_naturality (α : A ⟶ B) :
    F.map (sequentialLimOneMap α) ≫ sequentialLimOneComparison F B =
      sequentialLimOneComparison F A ≫
        sequentialLimOneMap (Functor.whiskerRight α F) := by
  apply (cancel_epi (F.map (sequentialLimOneπ A))).1
  rw [← Category.assoc, ← F.map_comp, sequentialLimOneπ_comp_map, F.map_comp,
    Category.assoc, map_sequentialLimOneπ_comp_comparison,
    map_sequentialLimOneπ_comp_comparison_assoc, sequentialLimOneπ_comp_map,
    sequentialProductMap_piComparison_assoc]

-- Keep the original implicit instance arguments of the product projection law.
set_option linter.unusedSectionVars false in
/-- The existing product comparison is natural in coefficient functors,
with the actual component transformation on every tower object. -/
@[reassoc]
theorem sequentialProductComparison_transformation {G : C ⥤ D}
    (τ : F ⟶ G) (A : ℕᵒᵖ ⥤ C) :
    τ.app (sequentialProduct A) ≫ piComparison G (fun n : ℕ => A.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialProductMap (Functor.whiskerLeft A τ) := by
  apply Pi.hom_ext
  intro n
  let X : ℕ → C := fun j => A.obj (op j)
  let π : sequentialProduct A ⟶ X n := Pi.π X n
  let πF : sequentialProduct (A ⋙ F) ⟶ F.obj (X n) :=
    Pi.π (fun j => F.obj (X j)) n
  let πG : sequentialProduct (A ⋙ G) ⟶ G.obj (X n) :=
    Pi.π (fun j => G.obj (X j)) n
  let cF : F.obj (sequentialProduct A) ⟶ sequentialProduct (A ⋙ F) := piComparison F X
  let cG : G.obj (sequentialProduct A) ⟶ sequentialProduct (A ⋙ G) := piComparison G X
  let t : A ⋙ F ⟶ A ⋙ G := Functor.whiskerLeft A τ
  let u := sequentialProductMap t
  let a := τ.app (sequentialProduct A)
  let b := τ.app (X n)
  have hF : cF ≫ πF = F.map π := piComparison_comp_π F X n
  have hG : cG ≫ πG = G.map π := piComparison_comp_π G X n
  have hu : u ≫ πG = πF ≫ b := sequentialProductMap_π t n
  have hτ : a ≫ G.map π = F.map π ≫ b := (τ.naturality π).symm
  change (a ≫ cG) ≫ πG = (cF ≫ u) ≫ πG
  have hleft : (a ≫ cG) ≫ πG = a ≫ G.map π :=
    (Category.assoc a cG πG).trans (congrArg (fun f => a ≫ f) hG)
  have hright : (cF ≫ u) ≫ πG = F.map π ≫ b :=
    (Category.assoc cF u πG).trans
      ((congrArg (fun f => cF ≫ f) hu).trans
        ((Category.assoc cF πF b).symm.trans (congrArg (fun f => f ≫ b) hF)))
  exact hleft.trans (hτ.trans hright.symm)

/-- The canonical lim¹ comparison also preserves coefficient
transformations, with no invertibility premise on the transformation. -/
@[reassoc]
theorem sequentialLimOneComparison_transformation {G : C ⥤ D}
    [G.Additive] [PreservesFiniteColimits G] (τ : F ⟶ G) (A : ℕᵒᵖ ⥤ C) :
    τ.app (sequentialLimOne A) ≫ sequentialLimOneComparison G A =
      sequentialLimOneComparison F A ≫
        sequentialLimOneMap (Functor.whiskerLeft A τ) := by
  apply (cancel_epi (F.map (sequentialLimOneπ A))).1
  rw [← Category.assoc, τ.naturality, Category.assoc,
    map_sequentialLimOneπ_comp_comparison,
    map_sequentialLimOneπ_comp_comparison_assoc, sequentialLimOneπ_comp_map,
    sequentialProductComparison_transformation_assoc]

/-- The existing actual lim¹ comparison assembles as a transformation of
functors on the whole category of inverse towers. -/
def sequentialLimOneCoefficientNat :
    sequentialLimOneFunctor (C := C) ⋙ F ⟶
      (Functor.whiskeringRight (ℕᵒᵖ) C D).obj F ⋙ sequentialLimOneFunctor (C := D) where
  app A := sequentialLimOneComparison F A
  naturality _ _ α := sequentialLimOneComparison_naturality F α

variable [PreservesLimitsOfShape (Discrete ℕ) F]

/-- Product preservation earns the functor isomorphism from the existing
actual coefficient comparison, not an assumed lim¹ isomorphism. -/
def sequentialLimOneCoefficientNatIso :
    sequentialLimOneFunctor (C := C) ⋙ F ≅
      (Functor.whiskeringRight (ℕᵒᵖ) C D).obj F ⋙ sequentialLimOneFunctor (C := D) :=
  NatIso.ofComponents (fun A => sequentialLimOneFunctorIso F A)
    (fun α => sequentialLimOneComparison_naturality F α)

/-- The functor isomorphism retains the same actual coefficient map. -/
@[simp]
theorem sequentialLimOneCoefficientNatIso_hom :
    (sequentialLimOneCoefficientNatIso F).hom = sequentialLimOneCoefficientNat F := by
  apply NatTrans.ext
  funext A
  change (sequentialLimOneFunctorIso F A).hom = sequentialLimOneComparison F A
  exact sequentialLimOneFunctorIso_hom F A

/-- The earned inverse retains the same coefficient square, with no
inverse for the coefficient transformation itself. -/
@[reassoc]
theorem sequentialLimOneCoefficient_inverse_transformation {G : C ⥤ D}
    [G.Additive] [PreservesFiniteColimits G]
    [PreservesLimitsOfShape (Discrete ℕ) G] (τ : F ⟶ G) (A : ℕᵒᵖ ⥤ C) :
    ((sequentialLimOneCoefficientNatIso F).app A).inv ≫ τ.app (sequentialLimOne A) =
      sequentialLimOneMap (Functor.whiskerLeft A τ) ≫
        ((sequentialLimOneCoefficientNatIso G).app A).inv := by
  let eF : F.obj (sequentialLimOne A) ≅ sequentialLimOne (A ⋙ F) :=
    sequentialLimOneFunctorIso F A
  let eG : G.obj (sequentialLimOne A) ≅ sequentialLimOne (A ⋙ G) :=
    sequentialLimOneFunctorIso G A
  let a := τ.app (sequentialLimOne A)
  let b := sequentialLimOneMap (Functor.whiskerLeft A τ)
  have h : a ≫ eG.hom = eF.hom ≫ b := sequentialLimOneComparison_transformation F τ A
  change eF.inv ≫ a = b ≫ eG.inv
  apply (cancel_epi eF.hom).1
  calc
    eF.hom ≫ eF.inv ≫ a = a := Iso.hom_inv_id_assoc eF a
    _ = a ≫ eG.hom ≫ eG.inv :=
      ((congrArg (fun f => a ≫ f) eG.hom_inv_id).trans (Category.comp_id a)).symm
    _ = (a ≫ eG.hom) ≫ eG.inv := (Category.assoc a eG.hom eG.inv).symm
    _ = (eF.hom ≫ b) ≫ eG.inv := congrArg (fun f => f ≫ eG.inv) h
    _ = eF.hom ≫ b ≫ eG.inv := Category.assoc eF.hom b eG.inv

end CategoryTheory.Limits

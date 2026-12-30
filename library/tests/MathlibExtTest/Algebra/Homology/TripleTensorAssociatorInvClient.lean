/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TripleTensor

/-!
# Inverse associator on triple-tensor summands

The two tests evaluate the inverse associator on a right-associated tridegree inclusion in
the total complex. They also check the same formula after postcomposition with a map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe v u w

namespace MathlibExtTest.Algebra.Homology.TripleTensorAssociatorInvClient

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [(curriedTensor C).Additive]
  [∀ Z : C, ((curriedTensor C).obj Z).Additive]
  {I : Type w} [AddMonoid I] [DecidableEq I]
  {c : ComplexShape I} [c.TensorSigns]

/-- Direct client for the inverse associator on triple-tensor summand inclusions. -/
public theorem associator_inv_client
    (K₁ K₂ K₃ : HomologicalComplex C c)
    [HomologicalComplex.HasTensor K₁ K₂]
    [HomologicalComplex.HasTensor K₂ K₃]
    [HomologicalComplex.HasTensor (HomologicalComplex.tensorObj K₁ K₂) K₃]
    [HomologicalComplex.HasTensor K₁ (HomologicalComplex.tensorObj K₂ K₃)]
    [HomologicalComplex.HasGoodTensor₁₂ K₁ K₂ K₃]
    [HomologicalComplex.HasGoodTensor₂₃ K₁ K₂ K₃]
    (i₁ i₂ i₃ j : I) (h : i₁ + i₂ + i₃ = j) :
    HomologicalComplex.ιTensorObj₃Right K₁ K₂ K₃ i₁ i₂ i₃ j h ≫
        (HomologicalComplex.associator K₁ K₂ K₃).inv.f j =
      (α_ (K₁.X i₁) (K₂.X i₂) (K₃.X i₃)).inv ≫
        HomologicalComplex.ιTensorObj₃Left K₁ K₂ K₃ i₁ i₂ i₃ j h :=
  HomologicalComplex.ιTensorObj₃Right_associator_inv K₁ K₂ K₃ i₁ i₂ i₃ j h

/-- Postcomposition client for the generated inverse-associator reassociation lemma. -/
public theorem associator_inv_assoc_client
    (K₁ K₂ K₃ : HomologicalComplex C c)
    [HomologicalComplex.HasTensor K₁ K₂]
    [HomologicalComplex.HasTensor K₂ K₃]
    [HomologicalComplex.HasTensor (HomologicalComplex.tensorObj K₁ K₂) K₃]
    [HomologicalComplex.HasTensor K₁ (HomologicalComplex.tensorObj K₂ K₃)]
    [HomologicalComplex.HasGoodTensor₁₂ K₁ K₂ K₃]
    [HomologicalComplex.HasGoodTensor₂₃ K₁ K₂ K₃]
    (i₁ i₂ i₃ j : I) (h : i₁ + i₂ + i₃ = j)
    {A : C} (f : (HomologicalComplex.tensorObj
      (HomologicalComplex.tensorObj K₁ K₂) K₃).X j ⟶ A) :
    HomologicalComplex.ιTensorObj₃Right K₁ K₂ K₃ i₁ i₂ i₃ j h ≫
        (HomologicalComplex.associator K₁ K₂ K₃).inv.f j ≫ f =
      (α_ (K₁.X i₁) (K₂.X i₂) (K₃.X i₃)).inv ≫
        HomologicalComplex.ιTensorObj₃Left K₁ K₂ K₃ i₁ i₂ i₃ j h ≫ f :=
  HomologicalComplex.ιTensorObj₃Right_associator_inv_assoc
    K₁ K₂ K₃ i₁ i₂ i₃ j h f

end MathlibExtTest.Algebra.Homology.TripleTensorAssociatorInvClient

end

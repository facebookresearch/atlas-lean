/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.Algebra.Homology.GradedTensorTower

/-!
# Graded tensor-tower projection and congruence tests

These examples check the tensor carrier, tensor-map and associator projections for
homological complexes. They also exercise graded congruence under carrier equalities
and heterogeneous component equalities, and recover ordinary equality for equal maps.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace MathlibExtTest.GradedTensorTower

universe v u w

section GradedCongruence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {I : Type w} [AddMonoid I]

/-- Direct client for replacing the two shallow maps after peeling a tensor layer. -/
example
    {X₁ X₂ Y₁ Y₂ X₁' X₂' Y₁' Y₂' : GradedObject I C}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    (f' : X₁' ⟶ X₂') (g' : Y₁' ⟶ Y₂')
    [GradedObject.HasTensor X₁ Y₁] [GradedObject.HasTensor X₂ Y₂]
    [GradedObject.HasTensor X₁' Y₁'] [GradedObject.HasTensor X₂' Y₂']
    (hX₁ : X₁ = X₁') (hX₂ : X₂ = X₂')
    (hY₁ : Y₁ = Y₁') (hY₂ : Y₂ = Y₂')
    (hf : HEq f f') (hg : HEq g g') (j : I) :
    HEq (GradedObject.Monoidal.tensorHom f g j)
      (GradedObject.Monoidal.tensorHom f' g' j) :=
  GradedObject.Monoidal.tensorHom_apply_heq f g f' g' hX₁ hX₂ hY₁ hY₂ hf hg j

/-- Direct client for replacing all three carriers of a graded associator. -/
example
    (X₁ X₂ X₃ X₁' X₂' X₃' : GradedObject I C)
    [GradedObject.HasTensor X₁ X₂] [GradedObject.HasTensor X₂ X₃]
    [GradedObject.HasTensor (GradedObject.Monoidal.tensorObj X₁ X₂) X₃]
    [GradedObject.HasTensor X₁ (GradedObject.Monoidal.tensorObj X₂ X₃)]
    [GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
    [GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
    [GradedObject.HasTensor X₁' X₂'] [GradedObject.HasTensor X₂' X₃']
    [GradedObject.HasTensor (GradedObject.Monoidal.tensorObj X₁' X₂') X₃']
    [GradedObject.HasTensor X₁' (GradedObject.Monoidal.tensorObj X₂' X₃')]
    [GradedObject.HasGoodTensor₁₂Tensor X₁' X₂' X₃']
    [GradedObject.HasGoodTensorTensor₂₃ X₁' X₂' X₃']
    (h₁ : X₁ = X₁') (h₂ : X₂ = X₂') (h₃ : X₃ = X₃') (j : I) :
    HEq ((GradedObject.Monoidal.associator X₁ X₂ X₃).hom j)
      ((GradedObject.Monoidal.associator X₁' X₂' X₃').hom j) :=
  GradedObject.Monoidal.associator_hom_apply_heq
    X₁ X₂ X₃ X₁' X₂' X₃' h₁ h₂ h₃ j

end GradedCongruence

section ComplexProjections

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [(curriedTensor C).Additive]
  [∀ Z : C, ((curriedTensor C).obj Z).Additive]
  {I : Type w} [AddMonoid I] [DecidableEq I]
  {c : ComplexShape I} [c.TensorSigns]

/-- The carrier projection rewrites from the complex tensor to the graded tensor. -/
example (K L : HomologicalComplex C c) [GradedObject.HasTensor K.X L.X] :
    (HomologicalComplex.tensorObj K L).X =
      GradedObject.Monoidal.tensorObj K.X L.X := by
  rw [HomologicalComplex.tensorObj_X_eq_graded]

/-- The tensor-map projection rewrites one complex layer to a graded map. -/
example
    {K₁ K₂ L₁ L₂ : HomologicalComplex C c}
    (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂)
    [GradedObject.HasTensor K₁.X K₂.X]
    [GradedObject.HasTensor L₁.X L₂.X] (j : I) :
    (HomologicalComplex.tensorHom f g).f j =
      GradedObject.Monoidal.tensorHom f.f g.f j := by
  rw [HomologicalComplex.tensorHom_f_eq_graded]

/-- The associator projection rewrites one complex layer to the graded associator. -/
example
    (K₁ K₂ K₃ : HomologicalComplex C c)
    [GradedObject.HasTensor K₁.X K₂.X]
    [GradedObject.HasTensor K₂.X K₃.X]
    [GradedObject.HasTensor (HomologicalComplex.tensorObj K₁ K₂).X K₃.X]
    [GradedObject.HasTensor K₁.X (HomologicalComplex.tensorObj K₂ K₃).X]
    [GradedObject.HasTensor
      (GradedObject.Monoidal.tensorObj K₁.X K₂.X) K₃.X]
    [GradedObject.HasTensor K₁.X
      (GradedObject.Monoidal.tensorObj K₂.X K₃.X)]
    [GradedObject.HasGoodTensor₁₂Tensor K₁.X K₂.X K₃.X]
    [GradedObject.HasGoodTensorTensor₂₃ K₁.X K₂.X K₃.X]
    (j : I) :
    (HomologicalComplex.associator K₁ K₂ K₃).hom.f j =
      (GradedObject.Monoidal.associator K₁.X K₂.X K₃.X).hom j := by
  rw [HomologicalComplex.associator_hom_f_eq_graded]

/-- The packaged tensor congruence leaves four shallow carrier equalities
plus two shallow `HEq` hypotheses. -/
example
    {K₁ K₂ L₁ L₂ K₁' K₂' L₁' L₂' : HomologicalComplex C c}
    (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂)
    (f' : K₁' ⟶ L₁') (g' : K₂' ⟶ L₂')
    [GradedObject.HasTensor K₁.X K₂.X]
    [GradedObject.HasTensor L₁.X L₂.X]
    [GradedObject.HasTensor K₁'.X K₂'.X]
    [GradedObject.HasTensor L₁'.X L₂'.X]
    (hK₁ : K₁.X = K₁'.X) (hL₁ : L₁.X = L₁'.X)
    (hK₂ : K₂.X = K₂'.X) (hL₂ : L₂.X = L₂'.X)
    (hf : HEq f.f f'.f) (hg : HEq g.f g'.f) (j : I) :
    HEq ((HomologicalComplex.tensorHom f g).f j)
      ((HomologicalComplex.tensorHom f' g').f j) :=
  HomologicalComplex.tensorHom_f_heq f g f' g' hK₁ hL₁ hK₂ hL₂ hf hg j

/-- Single-world `eq_of_heq` client: equal leaf maps give equal components. -/
example
    {K₁ K₂ L₁ L₂ : HomologicalComplex C c}
    (f f' : K₁ ⟶ L₁) (g g' : K₂ ⟶ L₂)
    [GradedObject.HasTensor K₁.X K₂.X]
    [GradedObject.HasTensor L₁.X L₂.X]
    (hf : f.f = f'.f) (hg : g.f = g'.f) (j : I) :
    (HomologicalComplex.tensorHom f g).f j =
      (HomologicalComplex.tensorHom f' g').f j := by
  apply eq_of_heq
  exact HomologicalComplex.tensorHom_f_heq f g f' g'
    rfl rfl rfl rfl (heq_of_eq hf) (heq_of_eq hg) j

/-- The packaged associator congruence leaves only three shallow carrier equalities. -/
example
    (K₁ K₂ K₃ L₁ L₂ L₃ : HomologicalComplex C c)
    [GradedObject.HasTensor K₁.X K₂.X]
    [GradedObject.HasTensor K₂.X K₃.X]
    [GradedObject.HasTensor (HomologicalComplex.tensorObj K₁ K₂).X K₃.X]
    [GradedObject.HasTensor K₁.X (HomologicalComplex.tensorObj K₂ K₃).X]
    [GradedObject.HasTensor
      (GradedObject.Monoidal.tensorObj K₁.X K₂.X) K₃.X]
    [GradedObject.HasTensor K₁.X
      (GradedObject.Monoidal.tensorObj K₂.X K₃.X)]
    [GradedObject.HasGoodTensor₁₂Tensor K₁.X K₂.X K₃.X]
    [GradedObject.HasGoodTensorTensor₂₃ K₁.X K₂.X K₃.X]
    [GradedObject.HasTensor L₁.X L₂.X]
    [GradedObject.HasTensor L₂.X L₃.X]
    [GradedObject.HasTensor (HomologicalComplex.tensorObj L₁ L₂).X L₃.X]
    [GradedObject.HasTensor L₁.X (HomologicalComplex.tensorObj L₂ L₃).X]
    [GradedObject.HasTensor
      (GradedObject.Monoidal.tensorObj L₁.X L₂.X) L₃.X]
    [GradedObject.HasTensor L₁.X
      (GradedObject.Monoidal.tensorObj L₂.X L₃.X)]
    [GradedObject.HasGoodTensor₁₂Tensor L₁.X L₂.X L₃.X]
    [GradedObject.HasGoodTensorTensor₂₃ L₁.X L₂.X L₃.X]
    (h₁ : K₁.X = L₁.X) (h₂ : K₂.X = L₂.X) (h₃ : K₃.X = L₃.X)
    (j : I) :
    HEq ((HomologicalComplex.associator K₁ K₂ K₃).hom.f j)
      ((HomologicalComplex.associator L₁ L₂ L₃).hom.f j) :=
  HomologicalComplex.associator_hom_f_heq
    K₁ K₂ K₃ L₁ L₂ L₃ h₁ h₂ h₃ j

end ComplexProjections

end MathlibExtTest.GradedTensorTower

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.CoefficientChainIso
public import MathlibExt.Algebra.Homology.AugmentedRows.CoefficientRows
public import MathlibExtTest.Algebra.Homology.AugmentedNatRowsInteger
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Abel

/-!
# Tensor coefficients that kill a nonzero integer augmentation

Tensoring integer modules with ZMod2 kills multiplication by two.
The tensor of the integer module is nevertheless nonzero, so this
functor sends the injective multiplication-by-two map to a nonmonic
zero map. The mapped integer augmentation is zero, while its augmented
row and signed cofiber chain comparisons remain isomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex
open HomologicalComplex₂.NatRowAugmentation AugmentedNatRowsInteger

namespace SignedAugmentedTensorTwoControl

/-- The coefficient module is ZMod2 over the integers. -/
abbrev T : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2)

/-- The additive coefficient functor tensors on the right by ZMod2. -/
abbrev H : ModuleCat ℤ ⥤ ModuleCat ℤ := tensorRight T

/-- The coefficient experiment uses the explicit doubling augmentation on the integer row. -/
def epsilonTwo : P.X 0 ⟶ A := 𝟙 A + 𝟙 A

/-- The single original row has zero incoming differential. -/
theorem epsilonTwo_boundary : P.d 1 0 ≫ epsilonTwo = 0 := by
  simp only [P, ChainComplex.single₀, HomologicalComplex.single_obj_d, zero_comp]

/-- The integer one tensored with the residue-class one is nonzero. -/
theorem one_tensor_one_ne_zero :
    (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2) ≠ 0 := by
  intro h
  have h' := congrArg (TensorProduct.lid ℤ (ZMod 2)) h
  simp only [TensorProduct.lid_tmul, one_smul, map_zero] at h'
  norm_num at h'

private theorem tensor_double_element_zero (M : ModuleCat ℤ)
    (t : M ⊗[ℤ] ZMod 2) : t + t = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
      have hy : y + y = 0 := by
        rw [← two_mul]
        norm_num
      rw [← TensorProduct.tmul_add, hy, TensorProduct.tmul_zero]
  | add u v hu hv =>
      calc
        (u + v) + (u + v) = (u + u) + (v + v) := by abel
        _ = 0 := by rw [hu, hv, zero_add]

/-- Twice the identity is zero on every module after tensor coefficients. -/
theorem tensor_double_identity_zero (M : ModuleCat ℤ) :
    (𝟙 (H.obj M) + 𝟙 (H.obj M) : H.obj M ⟶ H.obj M) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change t + t = 0
  exact tensor_double_element_zero M t

/-- Multiplication by two is a nonzero injective map of integer modules. -/
def doubling : Z ⟶ Z := 𝟙 Z + 𝟙 Z

/-- The integer doubling map is monic before tensor coefficients. -/
theorem doubling_mono : Mono doubling := by
  apply (ModuleCat.mono_iff_injective doubling).mpr
  intro x y h
  change x + x = y + y at h
  omega

/-- Tensor coefficients send the integer doubling map to zero. -/
theorem map_doubling_zero : H.map doubling = 0 := by
  rw [doubling, Functor.map_add, Functor.map_id]
  exact tensor_double_identity_zero Z

/-- The mapped integer doubling map is not monic. -/
theorem map_doubling_not_mono : ¬ Mono (H.map doubling) := by
  intro hm
  have h : (𝟙 (H.obj Z) : H.obj Z ⟶ H.obj Z) = 0 :=
    (cancel_mono (H.map doubling)).1 (by rw [map_doubling_zero]; simp)
  have h' := congrArg
    (fun f : H.obj Z ⟶ H.obj Z => f.hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2))) h
  change (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2) = 0 at h'
  exact one_tensor_one_ne_zero h'

/-- The mapped augmentation by two is zero as a chain map. -/
theorem map_twice_augmentation_zero :
    (H.mapHomologicalComplex (ComplexShape.down ℤ)).map epsilonTwo = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  change H.map (𝟙 (A.X n) + 𝟙 (A.X n)) = 0
  rw [Functor.map_add, Functor.map_id]
  exact tensor_double_identity_zero (A.X n)

/-- Augmenting after coefficients agrees with mapping the augmented row model. -/
def mappedRowsChart :
    (rowCoefficientFunctor H).obj (rows P A epsilonTwo epsilonTwo_boundary) ≅
      rows ((rowCoefficientFunctor H).obj P)
        ((H.mapHomologicalComplex (ComplexShape.down ℤ)).obj A)
        ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map epsilonTwo)
        (mappedRowAugmentation_boundary (hε := epsilonTwo_boundary) H) :=
  mapAugmentedRowsIso (hε := epsilonTwo_boundary) H

/-- The image augmented total is compared with the cofiber of its mapped augmentation. -/
def mappedChainChart :
    (H.mapHomologicalComplex (ComplexShape.down ℤ)).obj
      (augmentedTotal P A epsilonTwo epsilonTwo_boundary) ≅
        mappedCofiber P A epsilonTwo epsilonTwo_boundary H :=
  coefficientChainIso P A epsilonTwo epsilonTwo_boundary H

/-- The mapped chain chart still sends the target row to the second cofiber summand. -/
theorem mapped_target_inclusion :
    (H.mapHomologicalComplex (ComplexShape.down ℤ)).map
        (targetInclusionChainMap P A epsilonTwo epsilonTwo_boundary) ≫ mappedChainChart.hom =
      HomologicalComplex.homotopyCofiber.inr
        (mappedAugmentation P A epsilonTwo epsilonTwo_boundary H) :=
  map_targetInclusionChainMap_coefficientChainIso_hom P A epsilonTwo epsilonTwo_boundary H

end SignedAugmentedTensorTwoControl

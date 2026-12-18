/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HeterogeneousJointFunctorCoherence

/-!
# Order interchange of original heterogeneous equations and images

Swapping the two original zero equations gives mutually inverse actual
joint-kernel maps. Swapping the two original annihilated images gives the
dual cokernel maps. This interchange has no commutation hypothesis and
retains original coefficients and zero-preserving functor comparisons.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {X Y Z X' Y' Z' : C}

/-- The original common source earns the actual swap of heterogeneous joint equations. -/
def jointKernelSwap (b : X ⟶ Y) (c : X ⟶ Z) : jointKernel b c ⟶ jointKernel c b :=
  jointKernelLift c b (jointKernelι b c) (jointKernelι_second b c) (jointKernelι_first b c)

/-- The actual swap retains the literal original common-source inclusion. -/
@[reassoc (attr := simp)]
theorem jointKernelSwap_ι (b : X ⟶ Y) (c : X ⟶ Z) :
    jointKernelSwap b c ≫ jointKernelι c b = jointKernelι b c :=
  jointKernelLift_ι _ _ _ _ _

/-- Swapping twice is the actual identity, earned from original joint-kernel universality. -/
theorem jointKernelSwap_involutive (b : X ⟶ Y) (c : X ⟶ Z) :
    jointKernelSwap b c ≫ jointKernelSwap c b = 𝟙 (jointKernel b c) := by
  apply jointKernel_hom_ext b c
  rw [Category.assoc, jointKernelSwap_ι, jointKernelSwap_ι, Category.id_comp]

/-- The two original heterogeneous equations have their actual order-independent kernel Iso. -/
def jointKernelSwapIso (b : X ⟶ Y) (c : X ⟶ Z) : jointKernel b c ≅ jointKernel c b where
  hom := jointKernelSwap b c
  inv := jointKernelSwap c b
  hom_inv_id := jointKernelSwap_involutive b c
  inv_hom_id := jointKernelSwap_involutive c b

/-- Order interchange retains the common source and exchanges the two target coefficients. -/
theorem jointKernelSwap_naturality
    (b : X ⟶ Y) (c : X ⟶ Z) (b' : X' ⟶ Y') (c' : X' ⟶ Z')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') :
    jointKernelMap b c b' c' u v w hb hc ≫ jointKernelSwap b' c' =
      jointKernelSwap b c ≫ jointKernelMap c b c' b' u w v hc hb := by
  apply jointKernel_hom_ext c' b'
  simp only [Category.assoc, jointKernelSwap_ι, jointKernelMap_ι, jointKernelSwap_ι_assoc]

/-- The original common target earns the actual swap of heterogeneous annihilated images. -/
def jointCokernelSwap (b : Y ⟶ X) (c : Z ⟶ X) : jointCokernel b c ⟶ jointCokernel c b :=
  jointCokernelDesc b c (jointCokernelπ c b)
    (second_jointCokernelπ c b) (first_jointCokernelπ c b)

/-- The actual image swap retains the literal original common-target projection. -/
@[reassoc (attr := simp)]
theorem jointCokernelπ_swap (b : Y ⟶ X) (c : Z ⟶ X) :
    jointCokernelπ b c ≫ jointCokernelSwap b c = jointCokernelπ c b :=
  jointCokernelπ_desc _ _ _ _ _

/-- Swapping the two annihilated images twice is the actual native cokernel identity. -/
theorem jointCokernelSwap_involutive (b : Y ⟶ X) (c : Z ⟶ X) :
    jointCokernelSwap b c ≫ jointCokernelSwap c b = 𝟙 (jointCokernel b c) := by
  apply jointCokernel_hom_ext b c
  rw [← Category.assoc, jointCokernelπ_swap, jointCokernelπ_swap, Category.comp_id]

/-- The original two image sources have their actual order-independent joint-cokernel Iso. -/
def jointCokernelSwapIso (b : Y ⟶ X) (c : Z ⟶ X) :
    jointCokernel b c ≅ jointCokernel c b where
  hom := jointCokernelSwap b c
  inv := jointCokernelSwap c b
  hom_inv_id := jointCokernelSwap_involutive b c
  inv_hom_id := jointCokernelSwap_involutive c b

/-- Image-order interchange keeps the common target and exchanges original image coefficients. -/
theorem jointCokernelSwap_naturality
    (b : Y ⟶ X) (c : Z ⟶ X) (b' : Y' ⟶ X') (c' : Z' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') :
    jointCokernelMap b c b' c' u v w hb hc ≫ jointCokernelSwap b' c' =
      jointCokernelSwap b c ≫ jointCokernelMap c b c' b' u w v hc hb := by
  apply jointCokernel_hom_ext b c
  simp only [← Category.assoc, jointCokernelπ_swap, jointCokernelπ_map,
    jointCokernelπ_map_assoc]

variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasKernels D] [HasCokernels D] [HasBinaryProducts D] [HasBinaryCoproducts D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- Actual order interchange commutes with an arbitrary zero-preserving kernel coefficient. -/
theorem jointKernelSwap_comparison (b : X ⟶ Y) (c : X ⟶ Z) :
    F.map (jointKernelSwap b c) ≫ jointKernelComparison F c b =
      jointKernelComparison F b c ≫ jointKernelSwap (F.map b) (F.map c) := by
  apply jointKernel_hom_ext (F.map c) (F.map b)
  simp only [Category.assoc, jointKernelComparison_ι, jointKernelSwap_ι,
    jointKernelComparison_ι_assoc, ← F.map_comp]

/-- Actual image interchange commutes with the dual zero-preserving cokernel comparison. -/
theorem jointCokernelSwap_comparison (b : Y ⟶ X) (c : Z ⟶ X) :
    jointCokernelSwap (F.map b) (F.map c) ≫ jointCokernelComparison F c b =
      jointCokernelComparison F b c ≫ F.map (jointCokernelSwap b c) := by
  apply jointCokernel_hom_ext (F.map b) (F.map c)
  simp only [← Category.assoc, jointCokernelπ_comparison, jointCokernelπ_swap,
    ← F.map_comp]

end CategoryTheory.Limits.JointEquations

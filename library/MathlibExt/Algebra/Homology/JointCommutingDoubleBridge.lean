/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HeterogeneousJointCoefficientMaps
public import MathlibExt.Algebra.Homology.CommutingDoubleInterchange

/-!
# Original joint equations agree with the actual commuting double objects

Commutativity is needed only to form the native second restricted or
descended operator. When it holds, the original two-equation universal
properties give actual joint/double isomorphisms and retain every original
coefficient. No agreement isomorphism or naturality square is a premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

open CommutingOperators

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {X Y : C}

/-- The actual commuting double-kernel inclusion earns its joint-kernel lift. -/
def doubleToJointKernel (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleKernel b c h ⟶ jointKernel b c :=
  jointKernelLift b c (doubleKernelι b c h)
    (doubleKernelι_comp_first b c h) (doubleKernelι_comp_second b c h)

/-- The original double-to-joint map has its literal source-inclusion readout. -/
@[reassoc (attr := simp)]
theorem doubleToJointKernel_ι (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleToJointKernel b c h ≫ jointKernelι b c = doubleKernelι b c h :=
  jointKernelLift_ι _ _ _ _ _

/-- The actual joint inclusion earns its lift through the commuting double kernel. -/
def jointToDoubleKernel (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    jointKernel b c ⟶ doubleKernel b c h :=
  doubleKernelLift b c h (jointKernelι b c)
    (jointKernelι_first b c) (jointKernelι_second b c)

/-- The original joint-to-double map retains the same actual source inclusion. -/
@[reassoc (attr := simp)]
theorem jointToDoubleKernel_ι (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    jointToDoubleKernel b c h ≫ doubleKernelι b c h = jointKernelι b c :=
  doubleKernelLift_ι _ _ _ _ _ _

/-- Original universal properties earn the actual commuting double/joint kernel Iso. -/
def commutingDoubleJointKernelIso (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleKernel b c h ≅ jointKernel b c where
  hom := doubleToJointKernel b c h
  inv := jointToDoubleKernel b c h
  hom_inv_id := by
    apply doubleKernel_hom_ext b c h
    simp only [Category.assoc, jointToDoubleKernel_ι, doubleToJointKernel_ι,
      Category.id_comp]
  inv_hom_id := by
    apply jointKernel_hom_ext b c
    simp only [Category.assoc, doubleToJointKernel_ι, jointToDoubleKernel_ι,
      Category.id_comp]

/-- The joint projection earns descent from the actual commuting double cokernel. -/
def doubleToJointCokernel (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleCokernel b c h ⟶ jointCokernel b c :=
  doubleCokernelDesc b c h (jointCokernelπ b c)
    (first_jointCokernelπ b c) (second_jointCokernelπ b c)

/-- The original double-to-joint cokernel map retains its total projection. -/
@[reassoc (attr := simp)]
theorem doubleCokernelπ_toJoint (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleCokernelπ b c h ≫ doubleToJointCokernel b c h = jointCokernelπ b c :=
  doubleCokernelπ_desc _ _ _ _ _ _

/-- The double projection earns descent from the actual original joint cokernel. -/
def jointToDoubleCokernel (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    jointCokernel b c ⟶ doubleCokernel b c h :=
  jointCokernelDesc b c (doubleCokernelπ b c h)
    (first_comp_doubleCokernelπ b c h) (second_comp_doubleCokernelπ b c h)

/-- The original joint-to-double cokernel map retains the same total projection. -/
@[reassoc (attr := simp)]
theorem jointCokernelπ_toDouble (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    jointCokernelπ b c ≫ jointToDoubleCokernel b c h = doubleCokernelπ b c h :=
  jointCokernelπ_desc _ _ _ _ _

/-- Original universal properties earn the actual commuting double/joint cokernel Iso. -/
def commutingDoubleJointCokernelIso (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleCokernel b c h ≅ jointCokernel b c where
  hom := doubleToJointCokernel b c h
  inv := jointToDoubleCokernel b c h
  hom_inv_id := by
    apply doubleCokernel_hom_ext b c h
    simp only [← Category.assoc, doubleCokernelπ_toJoint, jointCokernelπ_toDouble,
      Category.comp_id]
  inv_hom_id := by
    apply jointCokernel_hom_ext b c
    simp only [← Category.assoc, jointCokernelπ_toDouble, doubleCokernelπ_toJoint,
      Category.comp_id]

/-- The actual kernel bridge retains original commuting-operator coefficient maps. -/
theorem commutingDoubleJointKernelIso_naturality
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    doubleKernelMap b c h b' c' h' u hb hc ≫
        (commutingDoubleJointKernelIso b' c' h').hom =
      (commutingDoubleJointKernelIso b c h).hom ≫ jointKernelMap b c b' c' u u u hb hc := by
  apply jointKernel_hom_ext b' c'
  simp only [commutingDoubleJointKernelIso, Category.assoc, doubleToJointKernel_ι,
    doubleKernelMap_ι, jointKernelMap_ι, doubleToJointKernel_ι_assoc]

/-- The actual cokernel bridge retains the same original commuting coefficient maps. -/
theorem commutingDoubleJointCokernelIso_naturality
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    doubleCokernelMap b c h b' c' h' u hb hc ≫
        (commutingDoubleJointCokernelIso b' c' h').hom =
      (commutingDoubleJointCokernelIso b c h).hom ≫
        jointCokernelMap b c b' c' u u u hb hc := by
  apply doubleCokernel_hom_ext b c h
  simp only [commutingDoubleJointCokernelIso, Category.assoc, doubleCokernelπ_toJoint,
    doubleCokernelπ_toJoint_assoc, doubleCokernelπ_map, doubleCokernelπ_map_assoc,
    jointCokernelπ_map]

end CategoryTheory.Limits.JointEquations

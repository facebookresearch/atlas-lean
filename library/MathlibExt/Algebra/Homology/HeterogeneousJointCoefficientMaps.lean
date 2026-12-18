/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HeterogeneousJointKernel
public import MathlibExt.Algebra.Homology.HeterogeneousJointCokernel

/-!
# Three independent original coefficient maps on joint equations

Original squares for `u,v,w` earn the actual joint-kernel and joint-cokernel
maps. They keep the original common-source or common-target coefficient.
Identity and composition retain all three coefficient maps, with no assumed
map on kernels, cokernels or commuting-operator structure.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {X Y Z X' Y' Z' X'' Y'' Z'' : C}

private theorem originalSquare_comp
    (b : X ⟶ Y) (b' : X' ⟶ Y') (b'' : X'' ⟶ Y'')
    (u : X ⟶ X') (u' : X' ⟶ X'') (v : Y ⟶ Y') (v' : Y' ⟶ Y'')
    (h : b ≫ v = u ≫ b') (h' : b' ≫ v' = u' ≫ b'') :
    b ≫ (v ≫ v') = (u ≫ u') ≫ b'' := by
  rw [← Category.assoc, h, Category.assoc, h', ← Category.assoc]

/-- Original heterogeneous squares earn the actual common-source kernel map. -/
def jointKernelMap (b : X ⟶ Y) (c : X ⟶ Z) (b' : X' ⟶ Y') (c' : X' ⟶ Z')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') :
    jointKernel b c ⟶ jointKernel b' c' :=
  jointKernelLift b' c' (jointKernelι b c ≫ u)
    (by rw [Category.assoc, ← hb, ← Category.assoc, jointKernelι_first, zero_comp])
    (by rw [Category.assoc, ← hc, ← Category.assoc, jointKernelι_second, zero_comp])

/-- The earned map on joint kernels retains its original common-source coefficient. -/
@[reassoc (attr := simp)]
theorem jointKernelMap_ι
    (b : X ⟶ Y) (c : X ⟶ Z) (b' : X' ⟶ Y') (c' : X' ⟶ Z')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') :
    jointKernelMap b c b' c' u v w hb hc ≫ jointKernelι b' c' =
      jointKernelι b c ≫ u := jointKernelLift_ι _ _ _ _ _

/-- Original heterogeneous image squares earn the actual common-target cokernel map. -/
def jointCokernelMap (b : Y ⟶ X) (c : Z ⟶ X) (b' : Y' ⟶ X') (c' : Z' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') :
    jointCokernel b c ⟶ jointCokernel b' c' :=
  jointCokernelDesc b c (u ≫ jointCokernelπ b' c')
    (by rw [← Category.assoc, hb, Category.assoc, first_jointCokernelπ, comp_zero])
    (by rw [← Category.assoc, hc, Category.assoc, second_jointCokernelπ, comp_zero])

/-- The earned map on joint cokernels retains its original common-target coefficient. -/
@[reassoc (attr := simp)]
theorem jointCokernelπ_map
    (b : Y ⟶ X) (c : Z ⟶ X) (b' : Y' ⟶ X') (c' : Z' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') :
    jointCokernelπ b c ≫ jointCokernelMap b c b' c' u v w hb hc =
      u ≫ jointCokernelπ b' c' := jointCokernelπ_desc _ _ _ _ _

/-- The actual identity triple of original coefficients gives the identity joint-kernel map. -/
theorem jointKernelMap_id (b : X ⟶ Y) (c : X ⟶ Z) :
    jointKernelMap b c b c (𝟙 X) (𝟙 Y) (𝟙 Z) (by simp) (by simp) = 𝟙 _ := by
  apply jointKernel_hom_ext b c
  simp only [jointKernelMap_ι, Category.comp_id, Category.id_comp]

/-- The actual identity triple gives the identity joint-cokernel map. -/
theorem jointCokernelMap_id (b : Y ⟶ X) (c : Z ⟶ X) :
    jointCokernelMap b c b c (𝟙 X) (𝟙 Y) (𝟙 Z) (by simp) (by simp) = 𝟙 _ := by
  apply jointCokernel_hom_ext b c
  simp only [jointCokernelπ_map, Category.id_comp, Category.comp_id]

/-- Joint-kernel maps compose the three original heterogeneous coefficients. -/
theorem jointKernelMap_comp
    (b : X ⟶ Y) (c : X ⟶ Z) (b' : X' ⟶ Y') (c' : X' ⟶ Z')
    (b'' : X'' ⟶ Y'') (c'' : X'' ⟶ Z'')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (u' : X' ⟶ X'') (v' : Y' ⟶ Y'') (w' : Z' ⟶ Z'')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c')
    (hb' : b' ≫ v' = u' ≫ b'') (hc' : c' ≫ w' = u' ≫ c'') :
    jointKernelMap b c b'' c'' (u ≫ u') (v ≫ v') (w ≫ w')
        (by exact originalSquare_comp b b' b'' u u' v v' hb hb')
        (by exact originalSquare_comp c c' c'' u u' w w' hc hc') =
      jointKernelMap b c b' c' u v w hb hc ≫
        jointKernelMap b' c' b'' c'' u' v' w' hb' hc' := by
  apply jointKernel_hom_ext b'' c''
  simp only [Category.assoc, jointKernelMap_ι, jointKernelMap_ι_assoc]

/-- Joint-cokernel maps compose the same original image coefficient triples. -/
theorem jointCokernelMap_comp
    (b : Y ⟶ X) (c : Z ⟶ X) (b' : Y' ⟶ X') (c' : Z' ⟶ X')
    (b'' : Y'' ⟶ X'') (c'' : Z'' ⟶ X'')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (u' : X' ⟶ X'') (v' : Y' ⟶ Y'') (w' : Z' ⟶ Z'')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c')
    (hb' : b' ≫ u' = v' ≫ b'') (hc' : c' ≫ u' = w' ≫ c'') :
    jointCokernelMap b c b'' c'' (u ≫ u') (v ≫ v') (w ≫ w')
        (by exact originalSquare_comp b b' b'' v v' u u' hb hb')
        (by exact originalSquare_comp c c' c'' w w' u u' hc hc') =
      jointCokernelMap b c b' c' u v w hb hc ≫
        jointCokernelMap b' c' b'' c'' u' v' w' hb' hc' := by
  apply jointCokernel_hom_ext b c
  simp only [Category.assoc, jointCokernelπ_map, jointCokernelπ_map_assoc]

end CategoryTheory.Limits.JointEquations

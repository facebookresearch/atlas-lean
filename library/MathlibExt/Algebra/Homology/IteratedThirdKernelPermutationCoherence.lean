/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.IteratedThirdJointCoefficientMaps

/-!
# Adjacent order changes of three actual joint-kernel equations

Each adjacent order change is the actual lift of the original total
inclusion, using the same three zero equations in their new order.
Original inclusion uniqueness earns both involutions and the braid law.
Four original coefficient maps commute with the two order changes.
No permutation or comparison-isomorphism outcome is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {X Y Z T X' Y' Z' T' : C}

/-- The actual first adjacent swap retains all three original zero equations. -/
def iteratedThirdKernelSwapFirst (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernel b c e ⟶ iteratedThirdKernel c b e :=
  iteratedThirdKernelLift c b e (iteratedThirdKernelι b c e)
    (iteratedThirdKernelι_second b c e) (iteratedThirdKernelι_first b c e)
    (iteratedThirdKernelι_third b c e)

/-- The actual second adjacent swap is the same total inclusion in the new equation order. -/
def iteratedThirdKernelSwapLast (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernel b c e ⟶ iteratedThirdKernel b e c :=
  iteratedThirdKernelLift b e c (iteratedThirdKernelι b c e)
    (iteratedThirdKernelι_first b c e) (iteratedThirdKernelι_third b c e)
    (iteratedThirdKernelι_second b c e)

/-- The first actual order change retains the literal original common-source inclusion. -/
@[reassoc (attr := simp)]
theorem iteratedThirdKernelSwapFirst_ι (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernelSwapFirst b c e ≫ iteratedThirdKernelι c b e =
      iteratedThirdKernelι b c e := iteratedThirdKernelLift_ι _ _ _ _ _ _ _

/-- The second actual order change retains that same original common source. -/
@[reassoc (attr := simp)]
theorem iteratedThirdKernelSwapLast_ι (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernelSwapLast b c e ≫ iteratedThirdKernelι b e c =
      iteratedThirdKernelι b c e := iteratedThirdKernelLift_ι _ _ _ _ _ _ _

/-- The actual first adjacent swap is involutive by original total-inclusion uniqueness. -/
theorem iteratedThirdKernelSwapFirst_involutive (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernelSwapFirst b c e ≫ iteratedThirdKernelSwapFirst c b e =
      𝟙 (iteratedThirdKernel b c e) := by
  apply iteratedThirdKernel_hom_ext b c e
  rw [Category.assoc, iteratedThirdKernelSwapFirst_ι,
    iteratedThirdKernelSwapFirst_ι, Category.id_comp]

/-- The actual last adjacent swap is involutive on the original third-kernel object. -/
theorem iteratedThirdKernelSwapLast_involutive (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernelSwapLast b c e ≫ iteratedThirdKernelSwapLast b e c =
      𝟙 (iteratedThirdKernel b c e) := by
  apply iteratedThirdKernel_hom_ext b c e
  rw [Category.assoc, iteratedThirdKernelSwapLast_ι,
    iteratedThirdKernelSwapLast_ι, Category.id_comp]

/-- The original three-equation lifts earn the actual adjacent-swap braid equality. -/
theorem iteratedThirdKernelSwap_braid (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernelSwapFirst b c e ≫ iteratedThirdKernelSwapLast c b e ≫
        iteratedThirdKernelSwapFirst c e b =
      iteratedThirdKernelSwapLast b c e ≫ iteratedThirdKernelSwapFirst b e c ≫
        iteratedThirdKernelSwapLast e b c := by
  apply iteratedThirdKernel_hom_ext e c b
  simp only [Category.assoc, iteratedThirdKernelSwapFirst_ι, iteratedThirdKernelSwapLast_ι]

/-- The first actual adjacent swap is an earned isomorphism on original equations. -/
def iteratedThirdKernelSwapFirstIso (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernel b c e ≅ iteratedThirdKernel c b e where
  hom := iteratedThirdKernelSwapFirst b c e
  inv := iteratedThirdKernelSwapFirst c b e
  hom_inv_id := iteratedThirdKernelSwapFirst_involutive b c e
  inv_hom_id := iteratedThirdKernelSwapFirst_involutive c b e

/-- The second actual adjacent swap is an earned isomorphism with the same original source. -/
def iteratedThirdKernelSwapLastIso (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernel b c e ≅ iteratedThirdKernel b e c where
  hom := iteratedThirdKernelSwapLast b c e
  inv := iteratedThirdKernelSwapLast b e c
  hom_inv_id := iteratedThirdKernelSwapLast_involutive b c e
  inv_hom_id := iteratedThirdKernelSwapLast_involutive b e c

/-- Four original coefficients retain the first adjacent order-change square. -/
theorem iteratedThirdKernelSwapFirst_naturality
    (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    (b' : X' ⟶ Y') (c' : X' ⟶ Z') (e' : X' ⟶ T')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') (he : e ≫ t = u ≫ e') :
    iteratedThirdKernelMap b c e b' c' e' u v w t hb hc he ≫
        iteratedThirdKernelSwapFirst b' c' e' =
      iteratedThirdKernelSwapFirst b c e ≫
        iteratedThirdKernelMap c b e c' b' e' u w v t hc hb he := by
  apply iteratedThirdKernel_hom_ext c' b' e'
  simp only [Category.assoc, iteratedThirdKernelMap_ι, iteratedThirdKernelSwapFirst_ι,
    iteratedThirdKernelSwapFirst_ι_assoc]

/-- Four original coefficients retain the last adjacent order-change square. -/
theorem iteratedThirdKernelSwapLast_naturality
    (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    (b' : X' ⟶ Y') (c' : X' ⟶ Z') (e' : X' ⟶ T')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') (he : e ≫ t = u ≫ e') :
    iteratedThirdKernelMap b c e b' c' e' u v w t hb hc he ≫
        iteratedThirdKernelSwapLast b' c' e' =
      iteratedThirdKernelSwapLast b c e ≫
        iteratedThirdKernelMap b e c b' e' c' u v t w hb he hc := by
  apply iteratedThirdKernel_hom_ext b' e' c'
  simp only [Category.assoc, iteratedThirdKernelMap_ι, iteratedThirdKernelSwapLast_ι,
    iteratedThirdKernelSwapLast_ι_assoc]

end CategoryTheory.Limits.JointEquations

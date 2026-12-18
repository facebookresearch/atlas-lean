/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.IteratedThirdJointCoefficientMaps
public import MathlibExt.Algebra.Homology.JointCokernelPushoutModel
public import MathlibExt.Algebra.Homology.HeterogeneousJointCoefficientCancellation

/-!
# Original three images retain their native coproduct and pushout groupings

The actual final cokernel and the native cokernel of the three original
image sources have inverse universal maps. The canonical native coproduct
associator retains their original order and the published joint pushout
model gives the pushout of the first-pair and third cokernel projections.
Four original coefficient maps retain the actual grouping square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {X Y Z T X' Y' Z' T' : C}

/-- The original three image conditions earn descent to the native coproduct cokernel. -/
def iteratedThirdCokernelToCoproduct (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernel b c e ⟶ jointCokernel (coprod.desc b c) e :=
  iteratedThirdCokernelDesc b c e (jointCokernelπ (coprod.desc b c) e)
    (by
      have h := congrArg (fun f : Y ⨿ Z ⟶ jointCokernel (coprod.desc b c) e =>
        coprod.inl ≫ f) (first_jointCokernelπ (coprod.desc b c) e)
      simpa only [← Category.assoc, coprod.inl_desc, comp_zero] using h)
    (by
      have h := congrArg (fun f : Y ⨿ Z ⟶ jointCokernel (coprod.desc b c) e =>
        coprod.inr ≫ f) (first_jointCokernelπ (coprod.desc b c) e)
      simpa only [← Category.assoc, coprod.inr_desc, comp_zero] using h)
    (second_jointCokernelπ (coprod.desc b c) e)

/-- The actual coproduct grouping retains the original total target projection. -/
@[reassoc (attr := simp)]
theorem iteratedThirdCokernelπ_toCoproduct (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernelπ b c e ≫ iteratedThirdCokernelToCoproduct b c e =
      jointCokernelπ (coprod.desc b c) e := iteratedThirdCokernelπ_desc _ _ _ _ _ _ _

/-- The native three-image coproduct cokernel earns the reverse original final descent. -/
def coproductToIteratedThirdCokernel (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    jointCokernel (coprod.desc b c) e ⟶ iteratedThirdCokernel b c e :=
  jointCokernelDesc (coprod.desc b c) e (iteratedThirdCokernelπ b c e) (by
    apply coprod.hom_ext
    · simpa only [← Category.assoc, coprod.inl_desc, comp_zero] using
        first_iteratedThirdCokernelπ b c e
    · simpa only [← Category.assoc, coprod.inr_desc, comp_zero] using
        second_iteratedThirdCokernelπ b c e) (third_iteratedThirdCokernelπ b c e)

/-- The reverse actual grouping retains the same original common-target projection. -/
@[reassoc (attr := simp)]
theorem coproductπ_toIteratedThirdCokernel (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    jointCokernelπ (coprod.desc b c) e ≫ coproductToIteratedThirdCokernel b c e =
      iteratedThirdCokernelπ b c e := jointCokernelπ_desc _ _ _ _ _

/-- Original universal properties earn the actual iterated/coproduct three-cokernel Iso. -/
def iteratedThirdCokernelCoproductIso (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernel b c e ≅ jointCokernel (coprod.desc b c) e where
  hom := iteratedThirdCokernelToCoproduct b c e
  inv := coproductToIteratedThirdCokernel b c e
  hom_inv_id := by
    apply iteratedThirdCokernel_hom_ext b c e
    simp only [← Category.assoc, iteratedThirdCokernelπ_toCoproduct,
      coproductπ_toIteratedThirdCokernel, Category.comp_id]
  inv_hom_id := by
    apply jointCokernel_hom_ext (coprod.desc b c) e
    simp only [← Category.assoc, coproductπ_toIteratedThirdCokernel,
      iteratedThirdCokernelπ_toCoproduct, Category.comp_id]

/-- Native coproduct associativity retains the three original heterogeneous image maps. -/
theorem threeCoproduct_grouping (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    (coprod.associator Y Z T).hom ≫ coprod.desc b (coprod.desc c e) =
      coprod.desc (coprod.desc b c) e := by
  apply coprod.hom_ext
  · apply coprod.hom_ext <;> simp [coprod.associator]
  · simp [coprod.associator]

/-- The original three-image cokernels are grouped by the canonical native associator. -/
def threeCoproductCokernelAssociator (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    jointCokernel (coprod.desc b c) e ≅ jointCokernel b (coprod.desc c e) :=
  cokernel.mapIso (coprod.desc (coprod.desc b c) e) (coprod.desc b (coprod.desc c e))
    (coprod.associator Y Z T) (Iso.refl X)
    (by simpa only [Category.comp_id] using (threeCoproduct_grouping b c e).symm)

/-- The actual three-cokernel pushout model uses the first-pair and third native projections. -/
def iteratedThirdCokernelPushoutIso (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X)
    [HasPushout (jointCokernelπ b c) (cokernel.π e)] :
    iteratedThirdCokernel b c e ≅ pushout (jointCokernelπ b c) (cokernel.π e) :=
  iteratedThirdCokernelCoproductIso b c e ≪≫ jointCokernelPushoutIso (coprod.desc b c) e

/-- The actual native pushout grouping keeps the original total target projection. -/
@[reassoc (attr := simp)]
theorem iteratedThirdCokernelπ_pushoutIso (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X)
    [HasPushout (jointCokernelπ b c) (cokernel.π e)] :
    iteratedThirdCokernelπ b c e ≫ (iteratedThirdCokernelPushoutIso b c e).hom =
      cokernelPushoutπ (coprod.desc b c) e := by
  rw [iteratedThirdCokernelPushoutIso, Iso.trans_hom, ← Category.assoc,
    iteratedThirdCokernelπ_toCoproduct, jointCokernelπ_toPushout]

/-- Four original image coefficients keep the actual iterated/coproduct grouping square. -/
theorem iteratedThirdCokernelCoproductIso_naturality
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X)
    (b' : Y' ⟶ X') (c' : Z' ⟶ X') (e' : T' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') (he : e ≫ u = t ≫ e') :
    iteratedThirdCokernelMap b c e b' c' e' u v w t hb hc he ≫
        (iteratedThirdCokernelCoproductIso b' c' e').hom =
      (iteratedThirdCokernelCoproductIso b c e).hom ≫
        jointCokernelMap (coprod.desc b c) e (coprod.desc b' c') e' u (coprod.map v w) t
          (jointCoefficientCoproduct_square b c b' c' u v w hb hc) he := by
  apply iteratedThirdCokernel_hom_ext b c e
  simp only [iteratedThirdCokernelCoproductIso, Category.assoc,
    iteratedThirdCokernelπ_map, iteratedThirdCokernelπ_map_assoc,
    iteratedThirdCokernelπ_toCoproduct, iteratedThirdCokernelπ_toCoproduct_assoc,
    jointCokernelπ_map, jointCokernelπ_map_assoc]

end CategoryTheory.Limits.JointEquations

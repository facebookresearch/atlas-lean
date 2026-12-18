/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# Actual joint cokernels of two heterogeneous original images

For `b : Y ⟶ X` and `c : Z ⟶ X`, the native cokernel of `coprod.desc b c`
has the universal property for the two original annihilation equations.
The two image sources may differ. No commutation, quotient model or exact
coefficient functor is supplied as an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasCokernels C] [HasBinaryCoproducts C] {W X Y Z : C}

/-- The actual joint cokernel uses the native coproduct of the original two image sources. -/
abbrev jointCokernel (b : Y ⟶ X) (c : Z ⟶ X) : C := cokernel (coprod.desc b c)

/-- The actual native joint-cokernel projection retains the original target object. -/
abbrev jointCokernelπ (b : Y ⟶ X) (c : Z ⟶ X) : X ⟶ jointCokernel b c :=
  cokernel.π (coprod.desc b c)

/-- The first original image is killed by the actual joint-cokernel projection. -/
@[reassoc (attr := simp)]
theorem first_jointCokernelπ (b : Y ⟶ X) (c : Z ⟶ X) : b ≫ jointCokernelπ b c = 0 := by
  have h := congrArg (fun f : Y ⨿ Z ⟶ jointCokernel b c => coprod.inl ≫ f)
    (cokernel.condition (coprod.desc b c))
  simpa only [← Category.assoc, coprod.inl_desc, comp_zero] using h

/-- The second independent original image is killed by the same native projection. -/
@[reassoc (attr := simp)]
theorem second_jointCokernelπ (b : Y ⟶ X) (c : Z ⟶ X) : c ≫ jointCokernelπ b c = 0 := by
  have h := congrArg (fun f : Y ⨿ Z ⟶ jointCokernel b c => coprod.inr ≫ f)
    (cokernel.condition (coprod.desc b c))
  simpa only [← Category.assoc, coprod.inr_desc, comp_zero] using h

/-- Two original annihilation equations earn the actual native joint-cokernel descent. -/
def jointCokernelDesc (b : Y ⟶ X) (c : Z ⟶ X)
    (q : X ⟶ W) (hb : b ≫ q = 0) (hc : c ≫ q = 0) : jointCokernel b c ⟶ W :=
  cokernel.desc (coprod.desc b c) q (by
    apply coprod.hom_ext
    · simpa only [← Category.assoc, coprod.inl_desc, comp_zero] using hb
    · simpa only [← Category.assoc, coprod.inr_desc, comp_zero] using hc)

/-- The actual joint-cokernel descent has the literal original target readout. -/
@[reassoc (attr := simp)]
theorem jointCokernelπ_desc (b : Y ⟶ X) (c : Z ⟶ X)
    (q : X ⟶ W) (hb : b ≫ q = 0) (hc : c ≫ q = 0) :
    jointCokernelπ b c ≫ jointCokernelDesc b c q hb hc = q := cokernel.π_desc _ _ _

/-- The original target projection determines maps out of the actual joint cokernel. -/
theorem jointCokernel_hom_ext (b : Y ⟶ X) (c : Z ⟶ X)
    {p q : jointCokernel b c ⟶ W}
    (h : jointCokernelπ b c ≫ p = jointCokernelπ b c ≫ q) : p = q :=
  (cancel_epi (jointCokernelπ b c)).mp h

/-- The actual descent is the unique map with its original total-projection readout. -/
theorem jointCokernelDesc_unique (b : Y ⟶ X) (c : Z ⟶ X)
    (q : X ⟶ W) (hb : b ≫ q = 0) (hc : c ≫ q = 0)
    (p : jointCokernel b c ⟶ W) (hp : jointCokernelπ b c ≫ p = q) :
    p = jointCokernelDesc b c q hb hc := by
  apply jointCokernel_hom_ext b c
  rw [hp, jointCokernelπ_desc]

/-- The joint descent respects original target postcomposition without a cokernel premise. -/
theorem jointCokernelDesc_postcomp {V : C} (b : Y ⟶ X) (c : Z ⟶ X)
    (q : X ⟶ W) (hb : b ≫ q = 0) (hc : c ≫ q = 0) (p : W ⟶ V) :
    jointCokernelDesc b c (q ≫ p)
        (by rw [← Category.assoc, hb, zero_comp])
        (by rw [← Category.assoc, hc, zero_comp]) = jointCokernelDesc b c q hb hc ≫ p := by
  apply jointCokernel_hom_ext b c
  rw [jointCokernelπ_desc, ← Category.assoc, jointCokernelπ_desc]

end CategoryTheory.Limits.JointEquations

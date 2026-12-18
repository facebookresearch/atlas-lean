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
# Actual joint kernels of two heterogeneous original equations

For `b : X ⟶ Y` and `c : X ⟶ Z`, the native kernel of `prod.lift b c`
has the universal property for both original zero equations. The two targets
can differ; no commuting-operator or stable-kernel hypothesis is needed.
The total inclusion and original lifts are actual native kernel maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasBinaryProducts C] {W X Y Z : C}

/-- The actual joint kernel uses the native product of the original two targets. -/
abbrev jointKernel (b : X ⟶ Y) (c : X ⟶ Z) : C := kernel (prod.lift b c)

/-- The actual native joint-kernel inclusion retains the original source object. -/
abbrev jointKernelι (b : X ⟶ Y) (c : X ⟶ Z) : jointKernel b c ⟶ X :=
  kernel.ι (prod.lift b c)

/-- The first original equation kills the actual joint-kernel inclusion. -/
@[reassoc (attr := simp)]
theorem jointKernelι_first (b : X ⟶ Y) (c : X ⟶ Z) : jointKernelι b c ≫ b = 0 := by
  have h := congrArg (fun f : jointKernel b c ⟶ Y ⨯ Z => f ≫ prod.fst)
    (kernel.condition (prod.lift b c))
  simpa only [Category.assoc, prod.lift_fst, zero_comp] using h

/-- The second independent original equation kills that same native inclusion. -/
@[reassoc (attr := simp)]
theorem jointKernelι_second (b : X ⟶ Y) (c : X ⟶ Z) : jointKernelι b c ≫ c = 0 := by
  have h := congrArg (fun f : jointKernel b c ⟶ Y ⨯ Z => f ≫ prod.snd)
    (kernel.condition (prod.lift b c))
  simpa only [Category.assoc, prod.lift_snd, zero_comp] using h

/-- Two original zero equations earn the actual native joint-kernel lift. -/
def jointKernelLift (b : X ⟶ Y) (c : X ⟶ Z)
    (q : W ⟶ X) (hb : q ≫ b = 0) (hc : q ≫ c = 0) : W ⟶ jointKernel b c :=
  kernel.lift (prod.lift b c) q (by
    apply prod.hom_ext
    · simpa only [Category.assoc, prod.lift_fst, zero_comp] using hb
    · simpa only [Category.assoc, prod.lift_snd, zero_comp] using hc)

/-- The actual joint-kernel lift has the literal original source readout. -/
@[reassoc (attr := simp)]
theorem jointKernelLift_ι (b : X ⟶ Y) (c : X ⟶ Z)
    (q : W ⟶ X) (hb : q ≫ b = 0) (hc : q ≫ c = 0) :
    jointKernelLift b c q hb hc ≫ jointKernelι b c = q := kernel.lift_ι _ _ _

/-- The original source inclusion determines every map into the actual joint kernel. -/
theorem jointKernel_hom_ext (b : X ⟶ Y) (c : X ⟶ Z)
    {p q : W ⟶ jointKernel b c}
    (h : p ≫ jointKernelι b c = q ≫ jointKernelι b c) : p = q :=
  (cancel_mono (jointKernelι b c)).mp h

/-- The actual native lift is the unique map with its original total-inclusion readout. -/
theorem jointKernelLift_unique (b : X ⟶ Y) (c : X ⟶ Z)
    (q : W ⟶ X) (hb : q ≫ b = 0) (hc : q ≫ c = 0)
    (p : W ⟶ jointKernel b c) (hp : p ≫ jointKernelι b c = q) :
    p = jointKernelLift b c q hb hc := by
  apply jointKernel_hom_ext b c
  rw [hp, jointKernelLift_ι]

/-- The joint lift respects original source precomposition without a kernel comparison premise. -/
theorem jointKernelLift_precomp {V : C} (b : X ⟶ Y) (c : X ⟶ Z)
    (q : W ⟶ X) (hb : q ≫ b = 0) (hc : q ≫ c = 0) (p : V ⟶ W) :
    jointKernelLift b c (p ≫ q)
        (by rw [Category.assoc, hb, comp_zero])
        (by rw [Category.assoc, hc, comp_zero]) = p ≫ jointKernelLift b c q hb hc := by
  apply jointKernel_hom_ext b c
  rw [jointKernelLift_ι, Category.assoc, jointKernelLift_ι]

end CategoryTheory.Limits.JointEquations

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HeterogeneousJointKernel

/-!
# The third original equation on an actual heterogeneous joint kernel

For three original maps with a common source, the first two give their
native joint kernel. Composing its inclusion with the third original map
gives a genuine native kernel diagram. Its total inclusion satisfies all
three original zero equations, with no operator commutation or stability
hypothesis. The original three equations earn its universal lift.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasBinaryProducts C] {X Y Z T V : C}

/-- The native third kernel retains the actual first-pair inclusion and third map. -/
abbrev iteratedThirdKernel (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) : C :=
  kernel (jointKernelι b c ≫ e)

/-- The actual third-kernel total inclusion has the original common source as target. -/
abbrev iteratedThirdKernelι (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernel b c e ⟶ X :=
  kernel.ι (jointKernelι b c ≫ e) ≫ jointKernelι b c

/-- The first original equation annihilates the actual third-kernel total inclusion. -/
@[reassoc (attr := simp)]
theorem iteratedThirdKernelι_first (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernelι b c e ≫ b = 0 := by
  rw [iteratedThirdKernelι, Category.assoc, jointKernelι_first, comp_zero]

/-- The second original equation is retained independently by the same total inclusion. -/
@[reassoc (attr := simp)]
theorem iteratedThirdKernelι_second (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernelι b c e ≫ c = 0 := by
  rw [iteratedThirdKernelι, Category.assoc, jointKernelι_second, comp_zero]

/-- The third original equation is killed by the actual final native kernel condition. -/
@[reassoc (attr := simp)]
theorem iteratedThirdKernelι_third (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernelι b c e ≫ e = 0 := by
  rw [iteratedThirdKernelι, Category.assoc, kernel.condition]

/-- Three original zero equations earn an actual lift through the third native kernel. -/
def iteratedThirdKernelLift (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) (q : V ⟶ X)
    (hb : q ≫ b = 0) (hc : q ≫ c = 0) (he : q ≫ e = 0) :
    V ⟶ iteratedThirdKernel b c e :=
  kernel.lift (jointKernelι b c ≫ e) (jointKernelLift b c q hb hc) (by
    rw [← Category.assoc, jointKernelLift_ι, he])

/-- The earned third-kernel lift has its literal original common-source readout. -/
@[reassoc (attr := simp)]
theorem iteratedThirdKernelLift_ι (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) (q : V ⟶ X)
    (hb : q ≫ b = 0) (hc : q ≫ c = 0) (he : q ≫ e = 0) :
    iteratedThirdKernelLift b c e q hb hc he ≫ iteratedThirdKernelι b c e = q := by
  rw [iteratedThirdKernelι, ← Category.assoc, iteratedThirdKernelLift,
    kernel.lift_ι, jointKernelLift_ι]

/-- The original common source determines every morphism into the actual third joint kernel. -/
theorem iteratedThirdKernel_hom_ext (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    {p q : V ⟶ iteratedThirdKernel b c e}
    (h : p ≫ iteratedThirdKernelι b c e = q ≫ iteratedThirdKernelι b c e) : p = q :=
  (cancel_mono (iteratedThirdKernelι b c e)).mp h

/-- The actual lift is uniquely determined by its original total-inclusion equation. -/
theorem iteratedThirdKernelLift_unique (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) (q : V ⟶ X)
    (hb : q ≫ b = 0) (hc : q ≫ c = 0) (he : q ≫ e = 0)
    (p : V ⟶ iteratedThirdKernel b c e) (hp : p ≫ iteratedThirdKernelι b c e = q) :
    p = iteratedThirdKernelLift b c e q hb hc he := by
  apply iteratedThirdKernel_hom_ext b c e
  rw [hp, iteratedThirdKernelLift_ι]

/-- The original third joint-kernel inclusion lifts back to its actual identity morphism. -/
theorem iteratedThirdKernelLift_total (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernelLift b c e (iteratedThirdKernelι b c e)
      (iteratedThirdKernelι_first b c e) (iteratedThirdKernelι_second b c e)
      (iteratedThirdKernelι_third b c e) = 𝟙 (iteratedThirdKernel b c e) := by
  apply iteratedThirdKernel_hom_ext b c e
  rw [iteratedThirdKernelLift_ι, Category.id_comp]

end CategoryTheory.Limits.JointEquations

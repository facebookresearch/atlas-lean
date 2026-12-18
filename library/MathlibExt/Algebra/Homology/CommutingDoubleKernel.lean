/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Actual double kernels of two commuting operators

For original operators `b,c : X ⟶ X` with `b ≫ c = c ≫ b`, the second
operator restricts to the actual native kernel of `b`. Its kernel is the
double kernel. The total inclusion is killed by both original operators,
and it has the universal property for those two original equations.
No simultaneous-kernel model or kernel-preservation hypothesis is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.CommutingOperators

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasKernels C]
  {X Y Z : C}

/-- The actual second kernel of the native restricted original operator. -/
abbrev doubleKernel (b c : X ⟶ X) (h : b ≫ c = c ≫ b) : C :=
  kernel (kernel.map b b c c h)

/-- The total inclusion retains the two original native kernel inclusions. -/
def doubleKernelι (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleKernel b c h ⟶ X :=
  kernel.ι (kernel.map b b c c h) ≫ kernel.ι b

/-- The total inclusion is monic because both original native inclusions are monic. -/
instance doubleKernelι_mono (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    Mono (doubleKernelι b c h) := by
  dsimp only [doubleKernelι]
  infer_instance

/-- The total original double-kernel inclusion is killed by the first operator. -/
@[reassoc (attr := simp)]
theorem doubleKernelι_comp_first (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleKernelι b c h ≫ b = 0 := by
  simp only [doubleKernelι, Category.assoc, kernel.condition, comp_zero]

/-- The actual restricted-operator square kills the same inclusion by the second operator. -/
@[reassoc (attr := simp)]
theorem doubleKernelι_comp_second (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleKernelι b c h ≫ c = 0 := by
  have hs : kernel.map b b c c h ≫ kernel.ι b = kernel.ι b ≫ c := by
    simp only [kernel.map, kernel.lift_ι]
  calc
    doubleKernelι b c h ≫ c =
        kernel.ι (kernel.map b b c c h) ≫ (kernel.ι b ≫ c) := Category.assoc _ _ _
    _ = kernel.ι (kernel.map b b c c h) ≫
        (kernel.map b b c c h ≫ kernel.ι b) := by rw [hs]
    _ = (kernel.ι (kernel.map b b c c h) ≫ kernel.map b b c c h) ≫
        kernel.ι b := (Category.assoc _ _ _).symm
    _ = 0 := by rw [kernel.condition, zero_comp]

/-- Two actual original zero equations earn the lift to the native double kernel. -/
def doubleKernelLift (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (q : Y ⟶ X) (hb : q ≫ b = 0) (hc : q ≫ c = 0) :
    Y ⟶ doubleKernel b c h := by
  have hk : kernel.lift b q hb ≫ kernel.map b b c c h = 0 := by
    apply (cancel_mono (kernel.ι b)).mp
    simp only [Category.assoc, kernel.map, kernel.lift_ι, zero_comp]
    rw [← Category.assoc, kernel.lift_ι, hc]
  exact kernel.lift (kernel.map b b c c h) (kernel.lift b q hb) hk

/-- The earned double-kernel lift has exactly the original total-inclusion readout. -/
@[reassoc (attr := simp)]
theorem doubleKernelLift_ι (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (q : Y ⟶ X) (hb : q ≫ b = 0) (hc : q ≫ c = 0) :
    doubleKernelLift b c h q hb hc ≫ doubleKernelι b c h = q := by
  simp only [doubleKernelLift, doubleKernelι, ← Category.assoc, kernel.lift_ι]

/-- The original total inclusion determines maps into the actual double kernel. -/
theorem doubleKernel_hom_ext (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    {f g : Y ⟶ doubleKernel b c h}
    (he : f ≫ doubleKernelι b c h = g ≫ doubleKernelι b c h) : f = g :=
  (cancel_mono (doubleKernelι b c h)).mp he

/-- Every map into the actual double kernel is its original universal lift. -/
theorem doubleKernelLift_unique (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (q : Y ⟶ X) (hb : q ≫ b = 0) (hc : q ≫ c = 0)
    (f : Y ⟶ doubleKernel b c h) (hf : f ≫ doubleKernelι b c h = q) :
    f = doubleKernelLift b c h q hb hc := by
  apply doubleKernel_hom_ext b c h
  rw [hf, doubleKernelLift_ι]

/-- Universal double-kernel lifts retain original precomposition. -/
theorem doubleKernelLift_precomp (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (q : Y ⟶ X) (hb : q ≫ b = 0) (hc : q ≫ c = 0) (p : Z ⟶ Y) :
    doubleKernelLift b c h (p ≫ q)
        (by rw [Category.assoc, hb, comp_zero])
        (by rw [Category.assoc, hc, comp_zero]) =
      p ≫ doubleKernelLift b c h q hb hc := by
  apply doubleKernel_hom_ext b c h
  rw [doubleKernelLift_ι, Category.assoc, doubleKernelLift_ι]

end CategoryTheory.Limits.CommutingOperators

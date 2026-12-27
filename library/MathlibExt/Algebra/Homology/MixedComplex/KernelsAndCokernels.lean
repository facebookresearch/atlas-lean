/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Colimits
public import MathlibExt.Algebra.Homology.MixedComplex.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Degreewise kernels and cokernels of mixed complexes

Evaluation reads a kernel inclusion and a cokernel quotient in the
coefficient category. In particular a morphism in one degree that
annihilates the incoming component descends through the genuine mixed
cokernel, with the same projection equation.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] {M N : MixedComplex C}

section Kernels

variable [HasFiniteLimits C]

/-- Evaluation in degree `n` preserves finite limits. -/
instance (n : ℕ) : PreservesFiniteLimits (evaluation C n) := by
  unfold evaluation
  infer_instance

/-- Evaluation of the mixed kernel fork in degree n. -/
def componentKernelFork (f : M ⟶ N) (n : ℕ) : KernelFork (f.underlying.f n) :=
  (KernelFork.ofι (kernel.ι f) (kernel.condition f)).map (evaluation C n)

/-- The kernel cone in degree n has the original kernel inclusion as its arrow. -/
@[simp]
theorem componentKernelFork_ι (f : M ⟶ N) (n : ℕ) :
    (componentKernelFork f n).ι = (kernel.ι f).underlying.f n :=
  rfl

/-- Evaluation sends the mixed kernel fork to a kernel fork in the coefficient category. -/
def componentKernelIsLimit (f : M ⟶ N) (n : ℕ) : IsLimit (componentKernelFork f n) :=
  KernelFork.mapIsLimit (KernelFork.ofι (kernel.ι f) (kernel.condition f))
    (kernelIsKernel f) (evaluation C n)

/-- A morphism annihilated by a component factors through the corresponding degree of the mixed kernel. -/
def componentKernelLift (f : M ⟶ N) (n : ℕ) {Z : C} (a : Z ⟶ M.underlying.X n)
    (h : a ≫ f.underlying.f n = 0) : Z ⟶ (kernel f).underlying.X n :=
  (KernelFork.IsLimit.lift' (componentKernelIsLimit f n) a h).1

/-- The componentwise lift followed by the mixed kernel inclusion gives the original morphism. -/
@[reassoc (attr := simp)]
theorem componentKernelLift_ι (f : M ⟶ N) (n : ℕ) {Z : C} (a : Z ⟶ M.underlying.X n)
    (h : a ≫ f.underlying.f n = 0) :
    componentKernelLift f n a h ≫ (kernel.ι f).underlying.f n = a :=
  (KernelFork.IsLimit.lift' (componentKernelIsLimit f n) a h).2

end Kernels

section Cokernels

variable [HasFiniteColimits C]

/-- Evaluation in degree `n` preserves finite colimits. -/
instance (n : ℕ) : PreservesFiniteColimits (evaluation C n) := by
  unfold evaluation
  infer_instance

/-- Evaluation of the mixed cokernel cofork in degree n. -/
def componentCokernelCofork (f : M ⟶ N) (n : ℕ) : CokernelCofork (f.underlying.f n) :=
  (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)).map (evaluation C n)

/-- The cokernel cofork in degree n has the original quotient as its arrow. -/
@[simp]
theorem componentCokernelCofork_π (f : M ⟶ N) (n : ℕ) :
    (componentCokernelCofork f n).π = (cokernel.π f).underlying.f n :=
  rfl

/-- Evaluation sends the mixed cokernel cofork to a cokernel cofork in the coefficient category. -/
def componentCokernelIsColimit (f : M ⟶ N) (n : ℕ) : IsColimit (componentCokernelCofork f n) :=
  CokernelCofork.mapIsColimit (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f))
    (cokernelIsCokernel f) (evaluation C n)

/-- A morphism that kills the incoming component descends from the corresponding
degree of the mixed cokernel. -/
def componentCokernelDesc (f : M ⟶ N) (n : ℕ) {Z : C} (a : N.underlying.X n ⟶ Z)
    (h : f.underlying.f n ≫ a = 0) : (cokernel f).underlying.X n ⟶ Z :=
  (CokernelCofork.IsColimit.desc' (componentCokernelIsColimit f n) a h).1

/-- The mixed cokernel projection followed by the componentwise descent is the original morphism. -/
@[reassoc (attr := simp)]
theorem π_componentCokernelDesc (f : M ⟶ N) (n : ℕ) {Z : C} (a : N.underlying.X n ⟶ Z)
    (h : f.underlying.f n ≫ a = 0) :
    (cokernel.π f).underlying.f n ≫ componentCokernelDesc f n a h = a :=
  (CokernelCofork.IsColimit.desc' (componentCokernelIsColimit f n) a h).2

end Cokernels

end MixedComplex

end

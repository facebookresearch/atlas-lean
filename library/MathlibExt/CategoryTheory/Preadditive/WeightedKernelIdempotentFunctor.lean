/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SplitFunctor
public import MathlibExt.CategoryTheory.Preadditive.SplitProjector
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.Tactic.Abel

/-!
# Actual idempotent kernels under arbitrary additive coefficient functors

An idempotent arrow $p:X\to X$ in a preadditive category has a split kernel whenever
that kernel exists. The existing canonical retraction satisfies $r\iota=1-p$ and
$\iota r=1$. Reusing the existing split-complement preservation theorem therefore shows
that every additive functor preserves this particular kernel. This does not imply that
an additive functor preserves unrelated kernels or is exact.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]
variable {X : C} (p : X ⟶ X) (hp : p ≫ p = p) [HasKernel p]

/-- **Every additive coefficient functor preserves an actual idempotent kernel.**
Let $p:X\to X$ satisfy $p^2=p$ in a preadditive category and suppose $\ker p$ exists.
For additive $F:C\to D$, the original canonical kernel retraction expresses
$p=1-r\iota$, so the native split-complement theorem earns preservation of this kernel.
No global exactness or preservation at another arrow is assumed.

Source: derived here.
-/
theorem preservesKernel_idempotent : PreservesLimit (parallelPair p 0) F := by
  apply preservesKernel_splitComplement F p (kernel.ι p) (projectorKernelRetraction p hp)
    (ι_projectorKernelRetraction p hp)
  rw [projectorKernelRetraction_ι]
  abel

/-- **The native idempotent-kernel comparison is an actual isomorphism.**
For additive $F:C\to D$ between preadditive categories, an idempotent $p:X\to X$,
and its indicated source and target kernels, preservation is earned from the canonical
original split pair. The native comparison $F(\ker p)\to\ker Fp$ is then invertible
without a global exactness premise or an assumed comparison outcome.

Source: derived here.
-/
theorem idempotent_kernel_comparison_isIso [HasKernel (F.map p)] :
    IsIso (kernelComparison p F) := by
  letI := preservesKernel_idempotent F p hp
  infer_instance

end CategoryTheory.Limits.WeightedKernel

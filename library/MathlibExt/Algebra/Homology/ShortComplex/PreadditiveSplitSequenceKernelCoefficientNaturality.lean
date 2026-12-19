/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.PreadditiveSplitSequenceExactCoefficientKernels

/-!
# Native kernel and cokernel comparisons of coherent split sequences

For a source-coherent split original sequence in an arbitrary preadditive
category, any additive target functor preserves its actual kernel and cokernel
arrows. Native PreservesKernel.iso and PreservesCokernel.iso therefore apply
at those exact arrows; original source squares give native comparison naturality.
This reduces repeated preservation hypotheses for researcher clients without
asserting that a nonexact coefficient functor preserves arbitrary kernels.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.PreadditiveSequenceNaturalSplitting

universe uI vI uC vC uD vD

variable {I : Type uI} [Category.{vI} I]
  {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [HasKernels C] [HasCokernels C] [HasKernels D] [HasCokernels D]
  {L : I ⥤ ShortComplex C} (σ : PreadditiveSequenceNaturalSplitting L)
  (E : C ⥤ D) [E.Additive]

/-- **The actual split original last arrow has its earned native coefficient kernel isomorphism.**
For X, σ makes f the kernel of original g. Every additive E preserves
this particular diagram by native mapped splitting, so the canonical
PreservesKernel.iso E g is available without an assumed preservation instance
for unrelated original arrows or an expected coefficient kernel model.

Source: derived here.
-/
def originalSplitKernelCoefficientIso (X : I) :
    E.obj (kernel (L.obj X).g) ≅ kernel (E.map (L.obj X).g) := by
  letI := σ.preservesOriginalSplitKernel E X
  exact PreservesKernel.iso E (L.obj X).g

/-- **The actual split original first arrow has its earned native coefficient cokernel isomorphism.**
For X, σ makes g the cokernel of original f. Native mapped splitting
proves E preserves that exact diagram, giving canonical PreservesCokernel.iso
without a general right-exactness premise or supplied cokernel comparison outcome.

Source: derived here.
-/
def originalSplitCokernelCoefficientIso (X : I) :
    E.obj (cokernel (L.obj X).f) ≅ cokernel (E.map (L.obj X).f) := by
  letI := σ.preservesOriginalSplitCokernel E X
  exact PreservesCokernel.iso E (L.obj X).f

/-- **The native kernel comparison is natural in actual source-sequence arrows.**
For u:X→Y, the original square gX;τ₃u=τ₂u;gY gives native kernel.map.
The two preservation instances are earned from σ rather than assumed for E.
Canonical kernel coefficient comparison then intertwines E of the original
kernel map with the mapped square's kernel map, preserving all original endpoints.

Source: derived here.
-/
theorem originalSplitKernelCoefficientIso_naturality {X Y : I} (u : X ⟶ Y) :
    kernel.map (E.map (L.obj X).g) (E.map (L.obj Y).g)
        (E.map (L.map u).τ₂) (E.map (L.map u).τ₃)
          (by rw [← E.map_comp, (L.map u).comm₂₃, E.map_comp]) ≫
        (σ.originalSplitKernelCoefficientIso E Y).inv =
      (σ.originalSplitKernelCoefficientIso E X).inv ≫
        E.map (kernel.map (L.obj X).g (L.obj Y).g
          (L.map u).τ₂ (L.map u).τ₃ (L.map u).comm₂₃) := by
  letI := σ.preservesOriginalSplitKernel E X
  letI := σ.preservesOriginalSplitKernel E Y
  exact kernel_map_comp_preserves_kernel_iso_inv (G := E) (f := (L.obj X).g) (L.obj Y).g
    (L.map u).τ₂ (L.map u).τ₃ (L.map u).comm₂₃

/-- **The native cokernel comparison is natural in actual source-sequence arrows.**
For u:X→Y, original fX;τ₂u=τ₁u;fY gives the native cokernel.map square.
Actual σ earns the relevant two preservation instances for any additive E.
Canonical comparison naturality therefore commutes on these particular cokernels,
without a blanket coefficient exactness or expected sequence isomorphism premise.

Source: derived here.
-/
theorem originalSplitCokernelCoefficientIso_naturality {X Y : I} (u : X ⟶ Y) :
    (σ.originalSplitCokernelCoefficientIso E X).hom ≫
        cokernel.map (E.map (L.obj X).f) (E.map (L.obj Y).f)
          (E.map (L.map u).τ₁) (E.map (L.map u).τ₂)
            (by rw [← E.map_comp, (L.map u).comm₁₂, E.map_comp]) =
      E.map (cokernel.map (L.obj X).f (L.obj Y).f
          (L.map u).τ₁ (L.map u).τ₂ (L.map u).comm₁₂) ≫
        (σ.originalSplitCokernelCoefficientIso E Y).hom := by
  letI := σ.preservesOriginalSplitCokernel E X
  letI := σ.preservesOriginalSplitCokernel E Y
  exact preserves_cokernel_iso_comp_cokernel_map (G := E) (f := (L.obj X).f) (L.obj Y).f
    (L.map u).τ₁ (L.map u).τ₂ (L.map u).comm₁₂

end CategoryTheory.ShortComplex.PreadditiveSequenceNaturalSplitting

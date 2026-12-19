/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberCoefficients

/-!
# Agreement of split-row and native-kernel fiber differences

When a short complex has a splitting and its last map has a kernel,
the kernel difference followed by the kernel inclusion and splitting
retraction is the first-endpoint difference. A first-endpoint
translation factors through the native kernel lift of the first map.
Thus the arbitrary-kernel construction specializes to the published
split-fiber construction with the original middle and endpoint maps.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S : ShortComplex C} [HasKernel S.g] (s : S.Splitting) {P : C} {y : P ⟶ S.X₃}

/-- The split difference is the retraction component of the native kernel difference.

\(d_s(x,z)=d_K(x,z)\star\iota_g\star r\).

Source: derived here. -/
theorem fiberDifference_eq_kernel_retraction (x z : S.endpointFiber y) :
    s.fiberDifference x z = kernelFiberDifference x z ≫ (kernel.ι S.g ≫ s.r) := by
  rw [← Category.assoc, kernelFiberDifference_ι]
  rfl

/-- First-endpoint translation is the corresponding native-kernel translation.

\(T_a(x)=T_{a\star\lambda_f}^K(x)\).

Source: derived here. -/
theorem fiberTranslate_eq_kernelTranslate (a : P ⟶ S.X₁) (x : S.endpointFiber y) :
    fiberTranslate a x = kernelFiberTranslate (a ≫ kernel.lift S.g S.f S.zero) x := by
  apply endpointFiber_ext
  change a ≫ S.f + x.val = (a ≫ kernel.lift S.g S.f S.zero) ≫ kernel.ι S.g + x.val
  rw [Category.assoc, kernel.lift_ι]

/-- The native kernel difference is the first difference followed by the native first-map lift.

\(d_K(x,z)=d_s(x,z)\star\lambda_f\).

Source: derived here. -/
theorem kernelFiberDifference_eq_first_lift (x z : S.endpointFiber y) :
    kernelFiberDifference x z = s.fiberDifference x z ≫ kernel.lift S.g S.f S.zero := by
  apply (cancel_mono (kernel.ι S.g)).mp
  rw [kernelFiberDifference_ι, Category.assoc, kernel.lift_ι, fiberDifference_comp_f]

/-- Choosing the section base makes the native-kernel chart agree with the split chart.

\(e^K_{\operatorname{base}_s(y)}(x)=e_{s,y}(x)\star\lambda_f\).

Source: derived here. -/
theorem kernelFiberEquiv_eq_split (x : S.endpointFiber y) :
    kernelFiberEquiv (s.fiberBase y) x = s.fiberEquiv y x ≫ kernel.lift S.g S.f S.zero :=
  s.kernelFiberDifference_eq_first_lift x (s.fiberBase y)

end CategoryTheory.ShortComplex.Splitting

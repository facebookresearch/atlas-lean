/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberMaps
public import MathlibExt.Algebra.Homology.ShortComplex.EndpointFiberCoefficients

/-!
# Kernel comparison and additive coefficient images of endpoint fibers

For an additive functor `H : C ⥤ D`, both `S.g` and `H.map S.g` are
assumed to have kernels. The native comparison map from `H(kernel S.g)`
to `kernel(H.map S.g)` carries the mapped difference of two lifts to
their difference in the mapped row. Equality of coefficient images is
therefore controlled by this actual composite, without assuming that
the comparison is an isomorphism.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S : ShortComplex C} [HasKernel S.g] {P : C}
  (H : C ⥤ D) [H.Additive] [HasKernel (H.map S.g)]

/-- The coefficient-mapped kernel difference followed by the native comparison is the
difference of the mapped lifts.

\(H(d_K(x,z))\star\kappa_H=d_{K_H}(H_*(x),H_*(z))\).

Source: derived here. -/
theorem kernelFiberDifference_map_comparison {y : P ⟶ S.X₃}
    (x z : S.endpointFiber y) :
    H.map (kernelFiberDifference x z) ≫ kernelComparison S.g H =
      kernelFiberDifference (endpointFiberMap H x) (endpointFiberMap H z) := by
  apply (cancel_mono (kernel.ι (H.map S.g))).mp
  rw [Category.assoc, kernelComparison_comp_ι, ← H.map_comp,
    kernelFiberDifference_ι, H.map_sub, kernelFiberDifference_ι]
  rfl

/-- Coefficient mapping carries a kernel translation through the native comparison.

\(H_*(T_k(x))=T_{H(k)\star\kappa_H}(H_*(x))\).

Source: derived here. -/
theorem kernelFiberTranslate_map_comparison (k : P ⟶ kernel S.g)
    {y : P ⟶ S.X₃} (x : S.endpointFiber y) :
    endpointFiberMap H (kernelFiberTranslate k x) =
      kernelFiberTranslate (H.map k ≫ kernelComparison S.g H) (endpointFiberMap H x) := by
  apply endpointFiber_ext
  change H.map (k ≫ kernel.ι S.g + x.val) =
    (H.map k ≫ kernelComparison S.g H) ≫ kernel.ι (H.map S.g) + H.map x.val
  rw [H.map_add, H.map_comp, Category.assoc, kernelComparison_comp_ι]

/-- Two coefficient images agree exactly when the compared kernel difference vanishes.

\(H_*(x)=H_*(z)\Longleftrightarrow H(d_K(x,z))\star\kappa_H=0\).

Source: derived here. -/
theorem kernelFiberMap_eq_iff_comparison_zero {y : P ⟶ S.X₃}
    (x z : S.endpointFiber y) :
    endpointFiberMap H x = endpointFiberMap H z ↔
      H.map (kernelFiberDifference x z) ≫ kernelComparison S.g H = 0 := by
  rw [kernelFiberDifference_map_comparison, kernelFiberDifference_eq_zero_iff]

/-- Monicity of the native comparison reduces equality to the mapped difference.

\(\kappa_H\text{ monic}\Longrightarrow
(H_*(x)=H_*(z)\Longleftrightarrow H(d_K(x,z))=0)\).

Source: derived here. -/
theorem kernelFiberMap_eq_iff_mapped_difference_zero [Mono (kernelComparison S.g H)]
    {y : P ⟶ S.X₃} (x z : S.endpointFiber y) :
    endpointFiberMap H x = endpointFiberMap H z ↔ H.map (kernelFiberDifference x z) = 0 := by
  rw [kernelFiberMap_eq_iff_comparison_zero]
  constructor
  · intro h
    apply (cancel_mono (kernelComparison S.g H)).mp
    simpa only [zero_comp] using h
  · intro h
    rw [h, zero_comp]

end CategoryTheory.ShortComplex

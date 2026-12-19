/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberSplitting
public import MathlibExtTest.Algebra.Homology.EndpointFiberTensorDifference

/-!
# A nonzero native-kernel fiber difference killed by tensor comparison

Use the split integer row and the two zero-endpoint fiber points from
`EndpointFiberTensorDifference`. Their difference is nonzero both in
the first-endpoint coordinates and in the native kernel coordinates.
Tensoring by `ZMod 2` kills the difference after the native kernel
comparison. This statement uses that comparison map itself, and does
not assume that it is an isomorphism or globally preserve kernels.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace KernelEndpointFiberTensorComparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.Splitting
open OriginalSplitPointTensorQuotientControl EndpointFiberTensorDifference

/-- The first-endpoint coordinate of the native kernel difference is twice the identity.

\(d_K(x,b)\star\iota_g\star r=2\,1_{\mathbb Z}\).

Source: derived here. -/
theorem native_difference_first_coordinate :
    kernelFiberDifference point base ≫ (kernel.ι S.g ≫ splitting.r) = twice := by
  rw [← fiberDifference_eq_kernel_retraction]
  exact difference_eq_twice

/-- The original native kernel difference is nonzero.

\(d_K(x,b)\ne0\).

Source: derived here. -/
theorem native_difference_ne_zero : kernelFiberDifference point base ≠ 0 := by
  intro h
  have hh := native_difference_first_coordinate
  rw [h, zero_comp] at hh
  exact twice_ne_zero hh.symm

/-- The mapped native kernel difference vanishes after the actual kernel comparison.

\(H(d_K(x,b))\star\kappa_H=0\).

Source: derived here. -/
theorem native_compared_difference_zero :
    H.map (kernelFiberDifference point base) ≫ kernelComparison S.g H = 0 := by
  exact (kernelFiberMap_eq_iff_comparison_zero H point base).mp mapped_point_eq_base

/-- Tensoring identifies the native-kernel translations with the mapped base.

\(H_*(T_{d_K(x,b)}(b))=H_*(b)\).

Source: derived here. -/
theorem native_translated_image_eq_base :
    endpointFiberMap H (kernelFiberTranslate (kernelFiberDifference point base) base) =
      endpointFiberMap H base := by
  rw [kernelFiberTranslate_difference]
  exact mapped_point_eq_base

end KernelEndpointFiberTensorComparison

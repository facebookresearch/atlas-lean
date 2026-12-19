/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiber

/-!
# Translation and change of origin in kernel endpoint fibers

For a short complex whose last map has a kernel, its fixed endpoint
fiber is acted on by `Hom(P,kernel S.g)`. Differences satisfy a
three-point cocycle, and the coordinates from any two chosen lifts
differ by translation by their kernel difference. These formulas use
only the native kernel inclusion and its monicity.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S : ShortComplex C} [HasKernel S.g] {P : C} {y : P ⟶ S.X₃}

/-- Zero kernel translation fixes every lift.

\(T_0(x)=x\).

Source: derived here. -/
theorem kernelFiberTranslate_zero (x : S.endpointFiber y) : kernelFiberTranslate 0 x = x := by
  apply endpointFiber_ext
  change (0 : P ⟶ kernel S.g) ≫ kernel.ι S.g + x.val = x.val
  rw [zero_comp, zero_add]

/-- Successive kernel translations add their translating maps.

\(T_k(T_l(x))=T_{k+l}(x)\).

Source: derived here. -/
theorem kernelFiberTranslate_add (k l : P ⟶ kernel S.g) (x : S.endpointFiber y) :
    kernelFiberTranslate k (kernelFiberTranslate l x) = kernelFiberTranslate (k + l) x := by
  apply endpointFiber_ext
  change k ≫ kernel.ι S.g + (l ≫ kernel.ι S.g + x.val) =
    (k + l) ≫ kernel.ι S.g + x.val
  rw [Preadditive.add_comp, add_assoc]

/-- Negative translation is the inverse of translation.

\(T_{-k}(T_k(x))=x\).

Source: derived here. -/
theorem kernelFiberTranslate_neg (k : P ⟶ kernel S.g) (x : S.endpointFiber y) :
    kernelFiberTranslate (-k) (kernelFiberTranslate k x) = x := by
  rw [kernelFiberTranslate_add, neg_add_cancel, kernelFiberTranslate_zero]

/-- The kernel differences satisfy a three-point cocycle.

\(d_K(x,z)=d_K(x,b)+d_K(b,z)\).

Source: derived here. -/
theorem kernelFiberDifference_cocycle (x b z : S.endpointFiber y) :
    kernelFiberDifference x z = kernelFiberDifference x b + kernelFiberDifference b z := by
  apply (cancel_mono (kernel.ι S.g)).mp
  rw [Preadditive.add_comp, kernelFiberDifference_ι, kernelFiberDifference_ι,
    kernelFiberDifference_ι]
  abel

/-- Reversing lifts negates their kernel difference.

\(d_K(x,z)=-d_K(z,x)\).

Source: derived here. -/
theorem kernelFiberDifference_symm (x z : S.endpointFiber y) :
    kernelFiberDifference x z = -kernelFiberDifference z x := by
  apply (cancel_mono (kernel.ι S.g)).mp
  rw [Preadditive.neg_comp, kernelFiberDifference_ι, kernelFiberDifference_ι]
  abel

/-- Changing the origin adds the difference of the two chosen origins.

\(e_z(x)=e_b(x)+d_K(b,z)\).

Source: derived here. -/
theorem kernelFiberEquiv_change_base (x b z : S.endpointFiber y) :
    kernelFiberEquiv z x = kernelFiberEquiv b x + kernelFiberDifference b z :=
  kernelFiberDifference_cocycle x b z

/-- Translation changes a difference by its translating kernel map.

\(d_K(T_k(x),z)=k+d_K(x,z)\).

Source: derived here. -/
theorem kernelFiberDifference_translate_left (k : P ⟶ kernel S.g)
    (x z : S.endpointFiber y) :
    kernelFiberDifference (kernelFiberTranslate k x) z = k + kernelFiberDifference x z := by
  rw [kernelFiberDifference_cocycle (kernelFiberTranslate k x) x z,
    kernelFiberDifference_translate]

/-- The same kernel translation on both lifts preserves their difference.

\(d_K(T_k(x),T_k(z))=d_K(x,z)\).

Source: derived here. -/
theorem kernelFiberDifference_translate_both (k : P ⟶ kernel S.g)
    (x z : S.endpointFiber y) :
    kernelFiberDifference (kernelFiberTranslate k x) (kernelFiberTranslate k z) =
      kernelFiberDifference x z := by
  apply (cancel_mono (kernel.ι S.g)).mp
  rw [kernelFiberDifference_ι, kernelFiberDifference_ι]
  change (k ≫ kernel.ι S.g + x.val) - (k ≫ kernel.ι S.g + z.val) = x.val - z.val
  abel

end CategoryTheory.ShortComplex

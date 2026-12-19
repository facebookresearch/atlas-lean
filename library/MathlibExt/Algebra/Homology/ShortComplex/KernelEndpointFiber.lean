/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.EndpointFiber
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Kernel coordinates for arbitrary endpoint fibers

Let `S` be a short complex in a preadditive category, and suppose `S.g`
has a kernel. Two middle lifts of the same endpoint differ by a unique
map to this kernel. Adding a kernel map translates a lift within its
fiber. Any chosen lift gives coordinates on that fiber; no splitting
of the row, epimorphic last map or nonempty-fiber hypothesis is hidden
in the construction.

The symbol `⋆` denotes diagrammatic composition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S : ShortComplex C} [HasKernel S.g] {P : C} {y : P ⟶ S.X₃}

/-- Two lifts of one endpoint have a middle difference killed by the last map.

\((x_{\rm mid}-z_{\rm mid})\star g=0\).

Source: derived here. -/
theorem endpointFiber_sub_comp_g (x z : S.endpointFiber y) :
    (x.val - z.val) ≫ S.g = 0 := by
  rw [Preadditive.sub_comp, x.property, z.property, sub_self]

/-- The native kernel lift records the difference of two middle lifts.

\(d_K(x,z)=\operatorname{kernel.lift}_g(x_{\rm mid}-z_{\rm mid})\).

Source: derived here. -/
def kernelFiberDifference (x z : S.endpointFiber y) : P ⟶ kernel S.g :=
  kernel.lift S.g (x.val - z.val) (endpointFiber_sub_comp_g x z)

/-- The kernel inclusion reconstructs the difference of the two lifts.

\(d_K(x,z)\star\iota_g=x_{\rm mid}-z_{\rm mid}\).

Source: derived here. -/
theorem kernelFiberDifference_ι (x z : S.endpointFiber y) :
    kernelFiberDifference x z ≫ kernel.ι S.g = x.val - z.val :=
  kernel.lift_ι _ _ _

/-- A kernel map translates a lift without changing its endpoint.

\(T_k(x)=k\star\iota_g+x_{\rm mid}\).

Source: derived here. -/
def kernelFiberTranslate (k : P ⟶ kernel S.g) (x : S.endpointFiber y) : S.endpointFiber y :=
  ⟨k ≫ kernel.ι S.g + x.val, by
    rw [Preadditive.add_comp, Category.assoc, kernel.condition,
      comp_zero, zero_add, x.property]⟩

/-- The kernel translation has its displayed middle representative.

\((T_k(x))_{\rm mid}=k\star\iota_g+x_{\rm mid}\).

Source: derived here. -/
theorem kernelFiberTranslate_val (k : P ⟶ kernel S.g) (x : S.endpointFiber y) :
    (kernelFiberTranslate k x).val = k ≫ kernel.ι S.g + x.val := rfl

/-- Translation by the difference takes the second lift to the first.

\(T_{d_K(x,z)}(z)=x\).

Source: derived here. -/
theorem kernelFiberTranslate_difference (x z : S.endpointFiber y) :
    kernelFiberTranslate (kernelFiberDifference x z) z = x := by
  apply endpointFiber_ext
  change kernelFiberDifference x z ≫ kernel.ι S.g + z.val = x.val
  rw [kernelFiberDifference_ι, sub_add_cancel]

/-- The difference of a translated lift and its base is the translating kernel map.

\(d_K(T_k(x),x)=k\).

Source: derived here. -/
theorem kernelFiberDifference_translate (k : P ⟶ kernel S.g) (x : S.endpointFiber y) :
    kernelFiberDifference (kernelFiberTranslate k x) x = k := by
  apply (cancel_mono (kernel.ι S.g)).mp
  rw [kernelFiberDifference_ι]
  change (k ≫ kernel.ι S.g + x.val) - x.val = k ≫ kernel.ι S.g
  exact add_sub_cancel_right _ _

/-- A difference vanishes exactly when its two lifts coincide.

\(d_K(x,z)=0\Longleftrightarrow x=z\).

Source: derived here. -/
theorem kernelFiberDifference_eq_zero_iff (x z : S.endpointFiber y) :
    kernelFiberDifference x z = 0 ↔ x = z := by
  constructor
  · intro h
    have hw := kernelFiberDifference_ι x z
    rw [h, zero_comp] at hw
    apply endpointFiber_ext
    exact sub_eq_zero.mp hw.symm
  · rintro rfl
    apply (cancel_mono (kernel.ι S.g)).mp
    rw [kernelFiberDifference_ι, sub_self, zero_comp]

/-- Any chosen lift gives kernel-Hom coordinates for its endpoint fiber.

\(e_b:\operatorname{Fiber}_S(P,y)\simeq\operatorname{Hom}(P,\ker g)\),
with \(e_b(x)=d_K(x,b)\) and \(e_b^{-1}(k)=T_k(b)\).

Source: derived here. -/
def kernelFiberEquiv (b : S.endpointFiber y) : S.endpointFiber y ≃ (P ⟶ kernel S.g) where
  toFun x := kernelFiberDifference x b
  invFun k := kernelFiberTranslate k b
  left_inv x := kernelFiberTranslate_difference x b
  right_inv k := kernelFiberDifference_translate k b

end CategoryTheory.ShortComplex

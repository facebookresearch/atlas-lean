/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomCommutators
public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberCoefficients

/-!
# Kernel displacement of noncommuting split-row endomorphisms

Let C be preadditive, let S have a splitting s and a kernel of g=S.g, and fix an
endpoint y:P→S₃. Put A_u=homMk s s 1 1 u and B_p=homMk s s p 1 0. The two orders
have identical last components, so their images of a lift x lie in the same fiber.
Their kernel displacement is the first-map lift of y⋆(u⋆p-u), independent of x.

For an additive H:C→D, assume only the existence of the mapped kernel. The coefficient
formula uses H(kernel.lift_g f) followed by the kernel comparison. The mapped splitting
earns the cancellation needed for the equality criterion; no comparison Iso is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits Splitting

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S : ShortComplex C} [HasKernel S.g] (s : S.Splitting)
  {P : C} {y : P ⟶ S.X₃}

/-- The inclusion of the kernel displacement is the endpoint's shear-dilation defect.

For x in the fiber of y, \(d_K(A_uB_px,B_pA_ux)\star\iota_g
 =y\star(u\star p-u)\star f\).

Source: derived here from the middle commutator and the kernel characteristic equation. -/
theorem kernelFiber_shear_dilation_difference_ι
    (u : S.X₃ ⟶ S.X₁) (p : S.X₁ ⟶ S.X₁) (x : S.endpointFiber y) :
    kernelFiberDifference
        (endpointFiberRowMap (homMk s s (𝟙 S.X₁) (𝟙 S.X₃) u ≫
          homMk s s p (𝟙 S.X₃) 0) x)
        (endpointFiberRowMap (homMk s s p (𝟙 S.X₃) 0 ≫
          homMk s s (𝟙 S.X₁) (𝟙 S.X₃) u) x) ≫ kernel.ι S.g =
      y ≫ (u ≫ p - u) ≫ S.f := by
  rw [kernelFiberDifference_ι]
  change x.val ≫
      (homMk s s (𝟙 S.X₁) (𝟙 S.X₃) u ≫ homMk s s p (𝟙 S.X₃) 0).τ₂ -
      x.val ≫
        (homMk s s p (𝟙 S.X₃) 0 ≫ homMk s s (𝟙 S.X₁) (𝟙 S.X₃) u).τ₂ =
    y ≫ (u ≫ p - u) ≫ S.f
  rw [← Preadditive.comp_sub, homMk_shear_dilation_middle_sub]
  simpa only [Category.assoc] using
    congrArg (fun z => z ≫ (u ≫ p - u) ≫ S.f) x.property

/-- The displacement is the canonical first-map lift of y⋆(u⋆p-u).

For a splitting s, \(d_K(A_uB_px,B_pA_ux)
 =\bigl(y\star(u\star p-u)\bigr)\star\operatorname{kernel.lift}_g(f)\).

Source: derived here by cancellation of the kernel inclusion. -/
theorem kernelFiber_shear_dilation_difference_eq_lift
    (u : S.X₃ ⟶ S.X₁) (p : S.X₁ ⟶ S.X₁) (x : S.endpointFiber y) :
    kernelFiberDifference
        (endpointFiberRowMap (homMk s s (𝟙 S.X₁) (𝟙 S.X₃) u ≫
          homMk s s p (𝟙 S.X₃) 0) x)
        (endpointFiberRowMap (homMk s s p (𝟙 S.X₃) 0 ≫
          homMk s s (𝟙 S.X₁) (𝟙 S.X₃) u) x) =
      (y ≫ (u ≫ p - u)) ≫ kernel.lift S.g S.f S.zero := by
  apply (cancel_mono (kernel.ι S.g)).1
  rw [kernelFiber_shear_dilation_difference_ι]
  simp only [Category.assoc, kernel.lift_ι]

/-- The two orders agree on a lift precisely when its endpoint defect vanishes.

For any x in the fiber of y, \(A_uB_px=B_pA_ux\iff y\star(u\star p-u)=0\).

Source: derived here using the monomorphism supplied by the source splitting. -/
theorem kernelFiber_shear_dilation_eq_iff
    (u : S.X₃ ⟶ S.X₁) (p : S.X₁ ⟶ S.X₁) (x : S.endpointFiber y) :
    endpointFiberRowMap (homMk s s (𝟙 S.X₁) (𝟙 S.X₃) u ≫
        homMk s s p (𝟙 S.X₃) 0) x =
      endpointFiberRowMap (homMk s s p (𝟙 S.X₃) 0 ≫
        homMk s s (𝟙 S.X₁) (𝟙 S.X₃) u) x ↔ y ≫ (u ≫ p - u) = 0 := by
  rw [← kernelFiberDifference_eq_zero_iff, kernelFiber_shear_dilation_difference_eq_lift]
  letI : Mono S.f := s.mono_f
  constructor
  · intro h
    apply (cancel_mono S.f).1
    have hi := congrArg (fun z => z ≫ kernel.ι S.g) h
    simpa only [Category.assoc, kernel.lift_ι, Limits.zero_comp] using hi
  · intro h
    rw [h, Limits.zero_comp]

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  (H : C ⥤ D) [H.Additive] [HasKernel (H.map S.g)]

/-- The coefficient displacement factors through the mapped first-map lift and comparison.

For additive H, \(H(d_K)\star\kappa_H
 =H\bigl(y\star(u\star p-u)\bigr)\star H(\operatorname{kernel.lift}_g f)
 \star\kappa_H\).

Source: derived here from the first-map factorization and functor composition. -/
theorem kernelFiber_shear_dilation_map_comparison
    (u : S.X₃ ⟶ S.X₁) (p : S.X₁ ⟶ S.X₁) (x : S.endpointFiber y) :
    H.map (kernelFiberDifference
        (endpointFiberRowMap (homMk s s (𝟙 S.X₁) (𝟙 S.X₃) u ≫
          homMk s s p (𝟙 S.X₃) 0) x)
        (endpointFiberRowMap (homMk s s p (𝟙 S.X₃) 0 ≫
          homMk s s (𝟙 S.X₁) (𝟙 S.X₃) u) x)) ≫ kernelComparison S.g H =
      H.map (y ≫ (u ≫ p - u)) ≫ H.map (kernel.lift S.g S.f S.zero) ≫
        kernelComparison S.g H := by
  rw [kernelFiber_shear_dilation_difference_eq_lift, H.map_comp, Category.assoc]

/-- Coefficient images commute exactly when H kills the endpoint defect.

For additive H and a lift x of y,
\(H_*(A_uB_px)=H_*(B_pA_ux)\iff H\bigl(y\star(u\star p-u)\bigr)=0\).
The mapped splitting supplies cancellation; preservation of arbitrary kernels is unused.

Source: derived here from the comparison characteristic and the mapped first monomorphism. -/
theorem kernelFiber_shear_dilation_map_eq_iff
    (u : S.X₃ ⟶ S.X₁) (p : S.X₁ ⟶ S.X₁) (x : S.endpointFiber y) :
    endpointFiberMap H
        (endpointFiberRowMap (homMk s s (𝟙 S.X₁) (𝟙 S.X₃) u ≫
          homMk s s p (𝟙 S.X₃) 0) x) =
      endpointFiberMap H
        (endpointFiberRowMap (homMk s s p (𝟙 S.X₃) 0 ≫
          homMk s s (𝟙 S.X₁) (𝟙 S.X₃) u) x) ↔
      H.map (y ≫ (u ≫ p - u)) = 0 := by
  rw [kernelFiberMap_eq_iff_comparison_zero, kernelFiber_shear_dilation_map_comparison]
  letI : Mono (H.map S.f) := (s.map H).mono_f
  constructor
  · intro h
    apply (cancel_mono (H.map S.f)).1
    have hi := congrArg (fun z => z ≫ kernel.ι (H.map S.g)) h
    simpa only [Category.assoc, kernelComparison_comp_ι, ← H.map_comp,
      kernel.lift_ι, Limits.zero_comp] using hi
  · intro h
    rw [h, Limits.zero_comp]

end CategoryTheory.ShortComplex

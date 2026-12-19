/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalIdealIntegerTensorMultiplication
public import MathlibExt.RingTheory.UnitExtensionIdealCoefficientMaps

/-!
# Original ring coefficients commute with actual ideal tensor multiplication

The original ring map gives the existing ideal additive coefficient map, then
its native integer linear map. Native tensor mapping retains both original
factors, and original ring multiplication gives the coefficient square with
the actual tensor product. The source and target ring worlds are independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS

namespace MathlibExt.OriginalHigherCupCoefficients

open MathlibExt.UnitExtensionCoefficients
open scoped TensorProduct

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **The original ideal ring coefficient is the native integer linear map.**
Fix independent rings \(R,S\), ideals \(I,J\), an original ring map
\(f:R\to S\), and original inclusion \(f(I)\subseteq J\). The existing ideal
additive map has the native integer-linear form
\[f_I:I\longrightarrow J,\qquad a\longmapsto f(a).\]
The original carriers and values are retained.

Source: derived here.
-/
def originalIdealIntegerCoefficientMap (I : Ideal R) (J : Ideal S)
    (f : R →+* S) (h : I ≤ J.comap f) : I →ₗ[ℤ] J :=
  (idealCoefficientAddMap I J f h).toIntLinearMap

/-- **The original ring coefficient retains its ideal value.**
For \(R,S,I,J,f,h\) above and original \(a\in I\),
\[f_I(a)=f(a)\quad\text{in the original target ideal}.\]
No ideal-image equality or bijectivity conclusion is assumed.

Source: derived here.
-/
theorem originalIdealIntegerCoefficientMap_value (I : Ideal R) (J : Ideal S)
    (f : R →+* S) (h : I ≤ J.comap f) (a : I) :
    (originalIdealIntegerCoefficientMap I J f h a).val = f a.val := rfl

/-- **The original ring map gives its actual top-ideal coefficient.**
With \(R,S,f\) above, the original top ideals have the integer coefficient
\[f_\top:\top_R\longrightarrow\top_S,\qquad a\longmapsto f(a).\]
The target membership is the original top ideal, not a replacement ring carrier.

Source: derived here.
-/
def originalTopIdealIntegerCoefficientMap (f : R →+* S) :
    (⊤ : Ideal R) →ₗ[ℤ] (⊤ : Ideal S) :=
  originalIdealIntegerCoefficientMap ⊤ ⊤ f (by intro a _; simp)

/-- **Original ring transport commutes with the actual ideal tensor multiplication.**
For \(R,S,I,J,f,h\) above, let \(\mu_I,\mu_J\) be the original integer
tensor multiplications. Then
\[\mu_J(f_I\otimes f_I)=f_\top\mu_I.\]
The simple-tensor calculation is the original identity \(f(ab)=f(a)f(b)\).
No tensor exactness, flatness or desired product comparison is assumed.

Source: derived here.
-/
theorem originalIdealIntegerTensorProduct_coefficient_square
    (I : Ideal R) (J : Ideal S) (f : R →+* S) (h : I ≤ J.comap f) :
    (originalIdealIntegerTensorProduct J).comp
        (TensorProduct.map (originalIdealIntegerCoefficientMap I J f h)
          (originalIdealIntegerCoefficientMap I J f h)) =
      (originalTopIdealIntegerCoefficientMap f).comp (originalIdealIntegerTensorProduct I) := by
  apply TensorProduct.ext
  intro a b
  apply Subtype.ext
  change f a.val * f b.val = f (a.val * b.val)
  exact (map_mul f a.val b.val).symm

/-- **Original annihilated ideal coefficients kill the actual transported tensor product.**
For the same original rings, ideals and maps, suppose the original ideal map is
zero on every coefficient. Then
\[\mu_J(f_I\otimes f_I)=0.\]
This is the actual original tensor route, not a conclusion about arbitrary
tensor monomorphisms or higher cup classes.

Source: derived here.
-/
theorem originalIdealIntegerTensorProduct_zero_of_coefficient_annihilation
    (I : Ideal R) (J : Ideal S) (f : R →+* S) (h : I ≤ J.comap f)
    (hf : ∀ a : I, idealCoefficientAddMap I J f h a = 0) :
    (originalIdealIntegerTensorProduct J).comp
      (TensorProduct.map (originalIdealIntegerCoefficientMap I J f h)
        (originalIdealIntegerCoefficientMap I J f h)) = 0 := by
  apply TensorProduct.ext
  intro a b
  have ha : originalIdealIntegerCoefficientMap I J f h a = 0 := hf a
  have hb : originalIdealIntegerCoefficientMap I J f h b = 0 := hf b
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, ha, hb,
    TensorProduct.zero_tmul, map_zero]

end MathlibExt.OriginalHigherCupCoefficients

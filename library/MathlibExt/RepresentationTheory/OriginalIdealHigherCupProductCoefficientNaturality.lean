/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalIdealHigherCupProductRepresentation
public import MathlibExt.RepresentationTheory.OriginalHigherContractedCupCoefficientNaturality

/-!
# Actual original ideal multiplication commutes with ring coefficients

The original ring map preserves ordered ideal products. On the existing
common-height native representations, this gives the actual coefficient-product
square. Published cup naturality then transports the computed contracted ideal
cup through original ring coefficients without a desired product-square premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS uG uH

namespace MathlibExt.OriginalHigherCupCoefficients

open CategoryTheory MonoidalCategory
open MathlibExt.UnitGroupLiftReconstruction.NativeBridge
open MathlibExt.UnitExtensionCoefficients MathlibExt.SquareZeroBoundary
open scoped TensorProduct

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S] {G : Type uG} [Group G]

/-- **Original ring coefficients commute with the actual native ideal product.**
Fix original independent rings \(R,S\), group \(G\), height \(H\), two-sided
ideals \(I,J\), and actual ring map \(f:R\to S\) with \(f(I)\subset J\).
Let \(\Phi_I,\Phi_\top\) be the existing original ideal/top coefficient maps,
and \(\mu_I,\mu_J\) the computed original multiplication morphisms. Then
\[\mu_I\Phi_\top=(\Phi_I\otimes\Phi_I)\mu_J.\]
The equality is earned from the original product identity \(f(ab)=f(a)f(b)\).

Source: derived here.
-/
theorem originalIdealHigherCupProduct_coefficient_square (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) :
    originalIdealHigherCupProductMorphism (S × H) I v ≫
        idealCoefficientNativeRepHomAtHeight H (⊤ : Ideal R) (⊤ : Ideal S)
          f (by intro a _; simp) v =
      (idealCoefficientNativeRepHomAtHeight H I J f h v ⊗ₘ
          idealCoefficientNativeRepHomAtHeight H I J f h v) ≫
        originalIdealHigherCupProductMorphism (R × H) J (mappedUnitGroupBase f v) := by
  apply Rep.Hom.ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext
  intro a b
  apply ULift.ext
  apply Subtype.ext
  change f (a.down.val * b.down.val) = f a.down.val * f b.down.val
  exact map_mul f _ _

/-- **Actual original ring coefficients retain the computed contracted ideal cup.**
For \(R,S,G,H,I,J,f,h,v\) above, let \(A_I,A_J\) be the existing lifted ideal
representations and \(\Phi_I,\Phi_\top\) their original coefficient maps.
For original \(x\in H^p(G,A_I)\), \(y\in H^q(G,A_I)\),
\[H^{p+q}(\Phi_\top)(x\smile_{\mu_I}y)
  =H^p(\Phi_I)x\smile_{\mu_J}H^q(\Phi_I)y.\]
The product square is computed from original ring values, not supplied as a hypothesis.

Source: derived here.
-/
theorem originalIdealContractedHigherCup_ring_transport (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (p q : ℕ)
    (x : groupCohomology (idealConjugationIntRepAtHeight (S × H) I v) p)
    (y : groupCohomology (idealConjugationIntRepAtHeight (S × H) I v) q) :
    groupCohomology.map (MonoidHom.id _)
        (idealCoefficientNativeRepHomAtHeight H (⊤ : Ideal R) (⊤ : Ideal S)
          f (by intro a _; simp) v) (p + q)
        (originalContractedHigherCup (originalIdealHigherCupProductMorphism (S × H) I v)
          p q (x ⊗ₜ[ULift.{max uR uS uG uH} ℤ] y)) =
      originalContractedHigherCup
        (originalIdealHigherCupProductMorphism (R × H) J (mappedUnitGroupBase f v)) p q
        (groupCohomology.map (MonoidHom.id _)
            (idealCoefficientNativeRepHomAtHeight H I J f h v) p x ⊗ₜ[_]
          groupCohomology.map (MonoidHom.id _)
            (idealCoefficientNativeRepHomAtHeight H I J f h v) q y) :=
  originalContractedHigherCup_coefficient_apply _ _
    (idealCoefficientNativeRepHomAtHeight H I J f h v)
    (idealCoefficientNativeRepHomAtHeight H I J f h v)
    (idealCoefficientNativeRepHomAtHeight H ⊤ ⊤ f (by intro a _; simp) v)
    (originalIdealHigherCupProduct_coefficient_square H I J f h v) p q x y

end MathlibExt.OriginalHigherCupCoefficients

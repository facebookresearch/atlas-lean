/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalHigherCupSquareZeroCoefficientProducts
public import MathlibExt.RingTheory.OriginalIdealNativeH1CoefficientComposition

/-!
# Original ideal higher cups retain independent ring and group coefficient worlds

Use the existing common-height integer ideal representation and actual original
ring coefficient maps on each factor. The published cup product and coefficient
naturality then retain those original maps in arbitrary degrees. No independent
cup, cohomology or representation factory is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR uS uH

namespace MathlibExt.OriginalHigherCupCoefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open MathlibExt.UnitGroupLiftReconstruction MathlibExt.UnitGroupLiftReconstruction.NativeBridge
open MathlibExt.SquareZeroBoundary
open scoped TensorProduct

variable {G : Type uG} [Group G] {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **Actual original ideal coefficients retain higher cup transport at a common height.**
Fix original rings \(R,S\), independent group \(G\), a height carrier \(H\),
two-sided ideals \(I_1,I_2\subset R\), \(J_1,J_2\subset S\), an actual ring
map \(f:R\to S\) with \(f(I_i)\subset J_i\), and original unit representation
\(v:G\to R^\times\). Let \(A_i,B_i\) be the existing common-height native
integer ideal representations and \(\Phi_i:A_i\to B_i\) their actual original
coefficient maps. The native higher cup satisfies
\[H^{p+q}(\Phi_1\otimes\Phi_2)(x\smile y)
  =H^p(\Phi_1)(x)\smile H^q(\Phi_2)(y).\]
The scalar and group lifts use the original common maximum height.

Source: derived here.
-/
theorem originalIdealHigherCup_ring_transport (H : Type uH)
    (I₁ I₂ : Ideal R) [I₁.IsTwoSided] [I₂.IsTwoSided]
    (J₁ J₂ : Ideal S) [J₁.IsTwoSided] [J₂.IsTwoSided]
    (f : R →+* S) (h₁ : I₁ ≤ J₁.comap f) (h₂ : I₂ ≤ J₂.comap f)
    (v : G →* Rˣ) (p q : ℕ)
    (x : groupCohomology (idealConjugationIntRepAtHeight (S × H) I₁ v) p)
    (y : groupCohomology (idealConjugationIntRepAtHeight (S × H) I₂ v) q) :
    groupCohomology.map (MonoidHom.id _)
        (idealCoefficientNativeRepHomAtHeight H I₁ J₁ f h₁ v ⊗ₘ
          idealCoefficientNativeRepHomAtHeight H I₂ J₂ f h₂ v) (p + q)
        (groupCohomology.cup _ _ _ _ p q (x ⊗ₜ[ULift.{max uG uR uS uH} ℤ] y)) =
      groupCohomology.cup _ _ _ _ p q
        (groupCohomology.map (MonoidHom.id _)
            (idealCoefficientNativeRepHomAtHeight H I₁ J₁ f h₁ v) p x ⊗ₜ[_]
          groupCohomology.map (MonoidHom.id _)
            (idealCoefficientNativeRepHomAtHeight H I₂ J₂ f h₂ v) q y) :=
  originalHigherCup_coefficient_transport
    (idealCoefficientNativeRepHomAtHeight H I₁ J₁ f h₁ v)
    (idealCoefficientNativeRepHomAtHeight H I₂ J₂ f h₂ v) p q x y

/-- **An original annihilated ideal factor kills the actual higher cup coefficient image.**
For the same original \(R,S,G,H,I_i,J_i,f,v,p,q,x,y\), suppose the actual
ideal coefficient map \(f_{I_1}:I_1\to J_1\) is zero pointwise. Then
\[H^{p+q}(\Phi_1\otimes\Phi_2)(x\smile y)=0.\]
The zero coefficient morphism is earned from original ideal values; no
cohomology-zero or tensor-exactness outcome is a premise.

Source: derived here.
-/
theorem originalIdealHigherCup_zero_of_first_ideal_annihilated (H : Type uH)
    (I₁ I₂ : Ideal R) [I₁.IsTwoSided] [I₂.IsTwoSided]
    (J₁ J₂ : Ideal S) [J₁.IsTwoSided] [J₂.IsTwoSided]
    (f : R →+* S) (h₁ : I₁ ≤ J₁.comap f) (h₂ : I₂ ≤ J₂.comap f)
    (v : G →* Rˣ) (hf : ∀ a : I₁, idealCoefficientAddMap I₁ J₁ f h₁ a = 0)
    (p q : ℕ)
    (x : groupCohomology (idealConjugationIntRepAtHeight (S × H) I₁ v) p)
    (y : groupCohomology (idealConjugationIntRepAtHeight (S × H) I₂ v) q) :
    groupCohomology.map (MonoidHom.id _)
        (idealCoefficientNativeRepHomAtHeight H I₁ J₁ f h₁ v ⊗ₘ
          idealCoefficientNativeRepHomAtHeight H I₂ J₂ f h₂ v) (p + q)
        (groupCohomology.cup _ _ _ _ p q (x ⊗ₜ[ULift.{max uG uR uS uH} ℤ] y)) = 0 := by
  apply originalHigherCup_zero_of_left_coefficient_kernel
    (idealCoefficientNativeRepHomAtHeight H I₁ J₁ f h₁ v)
    (idealCoefficientNativeRepHomAtHeight H I₂ J₂ f h₂ v) p q x y
  rw [idealCoefficientNativeRepHomAtHeight_eq_zero H I₁ J₁ f h₁ v hf]
  change (groupCohomology.functor _ _ p).map 0 _ = 0
  rw [Functor.map_zero] <;> rfl

end MathlibExt.OriginalHigherCupCoefficients

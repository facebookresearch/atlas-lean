/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.UnitConjugationSquareZeroIdeal
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Original ideal multiplication is an actual integer tensor coefficient map

Retain the original ring, ideal carrier and ordered product. Its integer
bilinear multiplication gives the native tensor lift into the original top
ideal. Square-zero products make this original coefficient map zero by the
native tensor universal property, without a cohomology or flatness premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR

namespace MathlibExt.OriginalHigherCupCoefficients

open scoped TensorProduct

variable {R : Type uR} [Ring R]

/-- **The original ordered ideal product is integer bilinear.**
Fix an arbitrary ring \(R\) and an original ideal \(I\). Its original ordered
product gives the integer bilinear map
\[b_I:I\times I\to\top_R,\qquad b_I(a,b)=ab.\]
Both original ideal carriers and the original ring multiplication are retained.

Source: derived here.
-/
def originalIdealIntegerBilinearProduct (I : Ideal R) : I →ₗ[ℤ] I →ₗ[ℤ] (⊤ : Ideal R) where
  toFun a :=
    { toFun := fun b => ⟨a.val * b.val, by simp⟩
      map_add' := by
        intro b c
        apply Subtype.ext
        exact mul_add a.val b.val c.val
      map_smul' := by
        intro z b
        apply Subtype.ext
        change a.val * (z • b.val) = z • (a.val * b.val)
        exact mul_smul_comm a.val z b.val }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact add_mul a.val b.val c.val
  map_smul' := by
    intro z a
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    change (z • a.val) * b.val = z • (a.val * b.val)
    exact smul_mul_assoc z a.val b.val

/-- **The actual original ideal product is the native integer tensor lift.**
For the original \(R,I,b_I\) above, the existing native tensor universal
property gives
\[\mu_I:I\otimes_{\mathbb Z}I\to\top_R,\qquad\mu_I(a\otimes b)=ab.\]
No replacement ring, ideal or quotient product is introduced.

Source: derived here.
-/
def originalIdealIntegerTensorProduct (I : Ideal R) : I ⊗[ℤ] I →ₗ[ℤ] (⊤ : Ideal R) :=
  TensorProduct.lift (originalIdealIntegerBilinearProduct I)

/-- **The native tensor coefficient retains the actual original product value.**
With \(R,I,\mu_I\) above and original \(a,b\in I\),
\[\mu_I(a\otimes b)=ab\quad\text{in the original top ideal}.\]
The displayed value keeps the original factor order.

Source: derived here.
-/
theorem originalIdealIntegerTensorProduct_tmul (I : Ideal R) (a b : I) :
    (originalIdealIntegerTensorProduct I (a ⊗ₜ[ℤ] b)).val = a.val * b.val := rfl

/-- **Original square-zero products earn the actual zero tensor coefficient.**
Fix the original \(R,I\) and assume \(ab=0\) for every original \(a,b\in I\).
Then the actual integer tensor coefficient satisfies
\[\mu_I=0.\]
This is derived from the original product values and native tensor universal
property; no zero coefficient map or higher cohomology conclusion is assumed.

Source: derived here.
-/
theorem originalIdealIntegerTensorProduct_zero_of_squareZero (I : Ideal R)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0) :
    originalIdealIntegerTensorProduct I = 0 := by
  apply TensorProduct.ext
  intro a b
  apply Subtype.ext
  change a.val * b.val = 0
  exact hI _ a.property _ b.property

/-- **Original unit conjugation preserves the ordered ideal coefficient product.**
Fix an original two-sided ideal \(I\), unit \(u\in R^\times\), and original
\(a,b\in I\). The actual conjugation maps satisfy
\[(uau^{-1})(ubu^{-1})=u(ab)u^{-1}.\]
Both sides retain the original ordered product and original unit inverse.

Source: derived here.
-/
theorem originalIdealProduct_unitConjugation_values (I : Ideal R) [I.IsTwoSided]
    (u : Rˣ) (a b : I) :
    (MathlibExt.SquareZeroBoundary.unitIdealConjugation I u a).val *
        (MathlibExt.SquareZeroBoundary.unitIdealConjugation I u b).val =
      (u : R) * (a.val * b.val) * (↑u⁻¹ : R) := by
  change ((u : R) * a.val * (↑u⁻¹ : R)) * ((u : R) * b.val * (↑u⁻¹ : R)) = _
  simp only [mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, one_mul]

end MathlibExt.OriginalHigherCupCoefficients

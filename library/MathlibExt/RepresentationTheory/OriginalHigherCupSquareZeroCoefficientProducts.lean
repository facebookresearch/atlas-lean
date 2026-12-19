/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalHigherCupGroupCoefficientTransport

/-!
# Original square-zero coefficient products kill actual higher cup images

Retain an actual representation coefficient product and its original simple-tensor
values. When those values are products of original square-zero ideal coefficients,
the coefficient morphism is zero by the native tensor universal property. Its
native group-cohomology map therefore kills the original higher cup in every degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace MathlibExt.OriginalHigherCupCoefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

variable {k G : Type u} [CommRing k] [Group G]

/-- **Original zero simple-tensor coefficient values earn the actual zero product morphism.**
Fix representations \(A,B,C\) of \(G\) over \(k\) and an actual original
coefficient product \(\mu:A\otimes B\to C\). If every original coefficient pair
satisfies \(\mu(a\otimes b)=0\), then
\[\mu=0.\]
The proof uses the native tensor universal property; the zero product is not
assumed as a morphism equality.

Source: derived here.
-/
theorem originalTensorCoefficient_zero_of_original_pair_values
    {A B C : Rep k G} (μ : A ⊗ B ⟶ C)
    (hμ : ∀ a : A.V, ∀ b : B.V, μ.hom (a ⊗ₜ[k] b) = 0) : μ = 0 := by
  apply Rep.Hom.ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext
  intro a b
  exact hμ a b

/-- **Actual zero original products kill higher cup coefficient images.**
For original \(k,G,A,B,C,\mu\) above, suppose every original simple-tensor value
of \(\mu\) is zero. For any original degrees \(p,q\) and classes \(x,y\),
\[H^{p+q}(\mu)(x\smile y)=0.\]
The cup and coefficient map are the existing native/public maps, and no tensor
flatness or desired higher cup conclusion is imposed.

Source: derived here.
-/
theorem originalHigherCup_zero_of_original_product_values
    {A B C : Rep k G} (μ : A ⊗ B ⟶ C)
    (hμ : ∀ a : A.V, ∀ b : B.V, μ.hom (a ⊗ₜ[k] b) = 0)
    (p q : ℕ) (x : groupCohomology A p) (y : groupCohomology B q) :
    groupCohomology.map (MonoidHom.id G) μ (p + q)
      (groupCohomology.cup G k A B p q (x ⊗ₜ[k] y)) = 0 := by
  have hz := originalTensorCoefficient_zero_of_original_pair_values μ hμ
  rw [hz]
  change (groupCohomology.functor k G (p + q)).map (0 : A ⊗ B ⟶ C) _ = 0
  rw [Functor.map_zero] <;> rfl

/-- **Original square-zero ideal multiplication earns zero coefficient products.**
Fix an original commutative ring \(R\), a square-zero ideal \(I\), and actual
representation coefficient carriers \(A,B,C\). Let original maps
\(a_0:A\to I\), \(b_0:B\to I\), and an injective original reader \(c_0:C\to R\)
retain the simple-tensor coefficient product by
\[c_0(\mu(a\otimes b))=a_0(a)b_0(b).\]
Then \(\mu=0\), because every original product in \(I\) is zero.

Source: derived here.
-/
theorem originalTensorCoefficient_zero_of_squareZero_ideal_values
    {R : Type u} [CommRing R] (I : Ideal R)
    {A B C : Rep k G} (μ : A ⊗ B ⟶ C)
    (a₀ : A.V → I) (b₀ : B.V → I) (c₀ : C.V →+ R)
    (hc : Function.Injective c₀)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (hμ : ∀ a : A.V, ∀ b : B.V,
      c₀ (μ.hom (a ⊗ₜ[k] b)) = (a₀ a).val * (b₀ b).val) : μ = 0 := by
  apply originalTensorCoefficient_zero_of_original_pair_values μ
  intro a b
  apply hc
  rw [map_zero, hμ, hI _ (a₀ a).property _ (b₀ b).property]

/-- **Original square-zero ideal coefficient products kill all higher cup images.**
For the same original \(R,I,A,B,C,\mu,a_0,b_0,c_0\) and product characteristics,
every original degree pair satisfies
\[H^{p+q}(\mu)(x\smile y)=0.\]
The injective reader detects actual coefficient values; no cup-vanishing or
cohomology outcome is used as a premise.

Source: derived here.
-/
theorem originalHigherCup_zero_of_squareZero_ideal_values
    {R : Type u} [CommRing R] (I : Ideal R)
    {A B C : Rep k G} (μ : A ⊗ B ⟶ C)
    (a₀ : A.V → I) (b₀ : B.V → I) (c₀ : C.V →+ R) (hc : Function.Injective c₀)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (hμ : ∀ a : A.V, ∀ b : B.V,
      c₀ (μ.hom (a ⊗ₜ[k] b)) = (a₀ a).val * (b₀ b).val)
    (p q : ℕ) (x : groupCohomology A p) (y : groupCohomology B q) :
    groupCohomology.map (MonoidHom.id G) μ (p + q)
      (groupCohomology.cup G k A B p q (x ⊗ₜ[k] y)) = 0 := by
  have hz := originalTensorCoefficient_zero_of_squareZero_ideal_values I μ a₀ b₀ c₀ hc hI hμ
  rw [hz]
  change (groupCohomology.functor k G (p + q)).map (0 : A ⊗ B ⟶ C) _ = 0
  rw [Functor.map_zero] <;> rfl

end MathlibExt.OriginalHigherCupCoefficients

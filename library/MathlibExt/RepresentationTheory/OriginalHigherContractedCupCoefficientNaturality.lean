/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalHigherCupConnectingCoefficientTransport
public import MathlibExt.RepresentationTheory.OriginalIdealTensorMultiplicationCoefficientNaturality

/-!
# Original coefficient contractions retain actual higher cup naturality

Keep an actual coefficient product after the published cup product. A commuting
square of original coefficient maps and products gives the actual contracted-cup
transport law by native cohomology composition. No expected cup square or product
isomorphism is assumed, and the original output map remains explicit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace MathlibExt.OriginalHigherCupCoefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

variable {k G : Type u} [CommRing k] [Group G]

/-- **An actual original coefficient product contracts the existing higher cup.**
Fix \(k,G\), representations \(A,B,C\), and an actual original coefficient
product \(\mu:A\otimes B\to C\). In degrees \(p,q\), the contracted cup is the
original composite
\[H^p(G,A)\otimes H^q(G,B)\xrightarrow{\smile}H^{p+q}(G,A\otimes B)
  \xrightarrow{H^{p+q}(\mu)}H^{p+q}(G,C).\]
The cup and output coefficient map are the existing published/native maps.

Source: derived here.
-/
def originalContractedHigherCup {A B C : Rep k G} (μ : A ⊗ B ⟶ C) (p q : ℕ) :
    groupCohomology A p ⊗ groupCohomology B q ⟶ groupCohomology C (p + q) :=
  groupCohomology.cup G k A B p q ≫ groupCohomology.map (MonoidHom.id G) μ (p + q)

/-- **Original coefficient-product squares give actual contracted-cup transport.**
Fix \(A,B,C,A',B',C'\), actual coefficient maps \(f,g,h\), and original
products \(\mu:A\otimes B\to C\), \(\mu':A'\otimes B'\to C'\).
Assume the original coefficient-product square \(\mu h=(f\otimes g)\mu'\).
Then in every original degree pair,
\[\smile_\mu H^{p+q}(h)=(H^p(f)\otimes H^q(g))\smile_{\mu'}.\]
The hypothesis is a square of original representation morphisms, not an assumed
cohomology or cup outcome.

Source: derived here.
-/
theorem originalContractedHigherCup_coefficient_square
    {A B C A' B' C' : Rep k G} (μ : A ⊗ B ⟶ C) (μ' : A' ⊗ B' ⟶ C')
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (w : μ ≫ h = (f ⊗ₘ g) ≫ μ')
    (p q : ℕ) :
    originalContractedHigherCup μ p q ≫ groupCohomology.map (MonoidHom.id G) h (p + q) =
      (groupCohomology.map (MonoidHom.id G) f p ⊗ₘ
        groupCohomology.map (MonoidHom.id G) g q) ≫ originalContractedHigherCup μ' p q := by
  dsimp only [originalContractedHigherCup]
  rw [Category.assoc, ← groupCohomology.map_id_comp, w, groupCohomology.map_id_comp]
  rw [← Category.assoc, groupCohomology.cup_naturality]
  simp only [Category.assoc]

/-- **The actual contracted higher cup retains original coefficient-class values.**
For the same original products and coefficient square, with original
\(x\in H^p(G,A)\), \(y\in H^q(G,B)\),
\[H^{p+q}(h)(x\smile_\mu y)=H^p(f)x\smile_{\mu'}H^q(g)y.\]
The output keeps the original product morphisms and ordered input tensor.

Source: derived here.
-/
theorem originalContractedHigherCup_coefficient_apply
    {A B C A' B' C' : Rep k G} (μ : A ⊗ B ⟶ C) (μ' : A' ⊗ B' ⟶ C')
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (w : μ ≫ h = (f ⊗ₘ g) ≫ μ')
    (p q : ℕ) (x : groupCohomology A p) (y : groupCohomology B q) :
    groupCohomology.map (MonoidHom.id G) h (p + q)
        (originalContractedHigherCup μ p q (x ⊗ₜ[k] y)) =
      originalContractedHigherCup μ' p q
        (groupCohomology.map (MonoidHom.id G) f p x ⊗ₜ[k]
          groupCohomology.map (MonoidHom.id G) g q y) := by
  have hw := congrArg (fun a => a (x ⊗ₜ[k] y))
    (originalContractedHigherCup_coefficient_square μ μ' f g h w p q)
  simpa only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] using hw

/-- **An original coefficient kernel kills the actual contracted higher cup image.**
For \(A,B,C,A',B',C',\mu,\mu',f,g,h,w,p,q,x,y\) above, if
\(H^p(f)x=0\) or \(H^q(g)y=0\), then
\[H^{p+q}(h)(x\smile_\mu y)=0.\]
The zero is derived from original input coefficient kernels and the original
product square, without flatness or a desired contracted-cup conclusion.

Source: derived here.
-/
theorem originalContractedHigherCup_zero_of_coefficient_kernel
    {A B C A' B' C' : Rep k G} (μ : A ⊗ B ⟶ C) (μ' : A' ⊗ B' ⟶ C')
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (w : μ ≫ h = (f ⊗ₘ g) ≫ μ')
    (p q : ℕ) (x : groupCohomology A p) (y : groupCohomology B q)
    (hxy : groupCohomology.map (MonoidHom.id G) f p x = 0 ∨
      groupCohomology.map (MonoidHom.id G) g q y = 0) :
    groupCohomology.map (MonoidHom.id G) h (p + q)
      (originalContractedHigherCup μ p q (x ⊗ₜ[k] y)) = 0 := by
  rw [originalContractedHigherCup_coefficient_apply μ μ' f g h w p q x y]
  rcases hxy with hx | hy
  · rw [hx, TensorProduct.zero_tmul]
    exact map_zero _
  · rw [hy, TensorProduct.tmul_zero]
    exact map_zero _

end MathlibExt.OriginalHigherCupCoefficients

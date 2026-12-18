/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.ProductRelationTensorKernels
public import MathlibExt.LinearAlgebra.Quotient.ProductRelationKernelNaturality

/-!
# Actual product tensor coefficient kernels retain original presentation naturality

An actual original presentation map intertwining coefficient End actions
maps the intrinsic tensor coefficient kernel into its target kernel.
The actual product tensor kernel chart retains the two original component
kernel maps, by native quotient product chart naturality.

All original kernel values and actual tensor relation quotients are
retained. No flatness, generic Ext-kernel factory or expected kernel comparison is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe uR vM vP vQ vN vL

namespace MathlibExt.ProductRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [CommRing R]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P P₀ P₁ : Type vP} [AddCommGroup P] [AddCommGroup P₀] [AddCommGroup P₁]
  [Module R P] [Module R P₀] [Module R P₁]
variable {Q Q₀ Q₁ : Type vQ} [AddCommGroup Q] [AddCommGroup Q₀] [AddCommGroup Q₁]
  [Module R Q] [Module R Q₀] [Module R Q₁]
variable {N N₀ N₁ : Type vN} [AddCommGroup N] [AddCommGroup N₀] [AddCommGroup N₁]
  [Module R N] [Module R N₀] [Module R N₁]
variable {L L₀ L₁ : Type vL} [AddCommGroup L] [AddCommGroup L₀] [AddCommGroup L₁]
  [Module R L] [Module R L₀] [Module R L₁]

/-- **The actual tensor presentation map preserves the original coefficient kernel.**

**Local data.** Fix a commutative ring R and R-modules P,Q,N,L in the declared universes. Let
A:P→ₗ[R]N, B:Q→ₗ[R]L, f:P→ₗ[R]Q, g:N→ₗ[R]L and h:g∘A=B∘f. Take x∈relationEndPairs A,
y∈relationEndPairs B with hg:g∘coefficientEnd x=coefficientEnd y∘g. Let bar
g=presentationQuotientMap A B f g h; K_g is its displayed native coefficient-kernel restriction. Fix
the actual R-module M; replace bar g by tensorPresentationMap M A B f g h and use the displayed
tensorRelationEnd kernels. The declared universe levels of R,M,P,Q,N,L are independent.

For \(gA=Bf\), \(gb_x=b_yg\), the original tensor map sends \(\ker T_x\) into \(\ker T_y\).

**Context.** The published actual tensor presentation action square retains original quotient
values. Native restriction therefore earns this coefficient kernel map.

Source: derived here.
-/
def tensorPresentationCoefficientKernelMap (A : P →ₗ[R] N) (B : Q →ₗ[R] L)
    (f : P →ₗ[R] Q) (g : N →ₗ[R] L) (h : g.comp A = B.comp f)
    (x : relationEndPairs A) (y : relationEndPairs B)
    (hg : g.comp (coefficientEnd x) = (coefficientEnd y).comp g) :
    (tensorRelationEnd M x).ker →ₗ[R] (tensorRelationEnd M y).ker :=
  ((tensorPresentationMap M A B f g h).domRestrict (tensorRelationEnd M x).ker).codRestrict
    (tensorRelationEnd M y).ker (by
      intro q
      change tensorRelationEnd M y (tensorPresentationMap M A B f g h q) = 0
      have hq := LinearMap.congr_fun
        (tensorPresentationMap_action (M := M) A B f g h x y hg) (q : _)
      change tensorPresentationMap M A B f g h (tensorRelationEnd M x q) =
        tensorRelationEnd M y (tensorPresentationMap M A B f g h q) at hq
      rw [q.property,map_zero] at hq
      exact hq.symm)

/-- **The actual product tensor kernel charts retain original presentation naturality.**

**Local data.** Fix a commutative ring R and the stated R-modules P_i,Q_i,N_i,L_i. Let
A_i:P_i→ₗ[R]N_i, B_i:Q_i→ₗ[R]L_i, f_i:P_i→ₗ[R]Q_i, g_i:N_i→ₗ[R]L_i with h_i:g_i∘A_i=B_i∘f_i. For
kernel statements take x_i∈relationEndPairs A_i, y_i∈relationEndPairs B_i and
hg_i:g_i∘coefficientEnd x_i=coefficientEnd y_i∘g_i. Put c_A=productQuotientChart A_0 A_1 and
c_B=productQuotientChart B_0 B_1; tensor statements additionally fix an R-module M and use the
actual tensor chart c_{M,A},c_{M,B} and tensorPresentationMap. The two P_i carriers share vP, the
two Q_i share vQ, the two N_i share vN and the two L_i share vL; these four universe levels and the
ring level are independent. Define \(c_{K,M,A}\) and \(c_{K,M,B}\) to be productTensorKernelChart
(M:=M) x_0 x_1 and productTensorKernelChart (M:=M) y_0 y_1. Define
\(K_{g_i}:\ker(\operatorname{tensorRelationEnd} M\,x_i) \to_R \ker(\operatorname{tensorRelationEnd}
M\,y_i)\) to be tensorPresentationCoefficientKernelMap (M:=M) A_i B_i f_i g_i h_i x_i y_i hg_i.
Define \(K_{g_0,g_1}\) by the same actual constructor on the product data and the proved
productPresentation_square and productCoefficient_square.

One has \(c_{K,M,B}K_{g_0,g_1}=(K_{g_0}\times K_{g_1})c_{K,M,A}\).

**Context.** The actual tensor presentation quotient chart naturality retains both underlying
component classes. The native kernel restrictions retain the same actual zero equations.

Source: derived here.
-/
theorem productTensorKernelChart_naturality (A₀ : P₀ →ₗ[R] N₀) (A₁ : P₁ →ₗ[R] N₁)
    (B₀ : Q₀ →ₗ[R] L₀) (B₁ : Q₁ →ₗ[R] L₁) (f₀ : P₀ →ₗ[R] Q₀) (f₁ : P₁ →ₗ[R] Q₁)
    (g₀ : N₀ →ₗ[R] L₀) (g₁ : N₁ →ₗ[R] L₁)
    (h₀ : g₀.comp A₀ = B₀.comp f₀) (h₁ : g₁.comp A₁ = B₁.comp f₁)
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁)
    (y₀ : relationEndPairs B₀) (y₁ : relationEndPairs B₁)
    (hg₀ : g₀.comp (coefficientEnd x₀) = (coefficientEnd y₀).comp g₀)
    (hg₁ : g₁.comp (coefficientEnd x₁) = (coefficientEnd y₁).comp g₁) :
    (productTensorKernelChart (M := M) y₀ y₁).toLinearMap.comp
      (tensorPresentationCoefficientKernelMap (M := M) (A₀.prodMap A₁) (B₀.prodMap B₁)
        (f₀.prodMap f₁) (g₀.prodMap g₁)
        (productPresentation_square A₀ A₁ B₀ B₁ f₀ f₁ g₀ g₁ h₀ h₁)
        (productRelationPair x₀ x₁) (productRelationPair y₀ y₁)
        (productCoefficient_square g₀ g₁ x₀ x₁ y₀ y₁ hg₀ hg₁)) =
    ((tensorPresentationCoefficientKernelMap (M := M) A₀ B₀ f₀ g₀ h₀ x₀ y₀ hg₀).prodMap
      (tensorPresentationCoefficientKernelMap (M := M) A₁ B₁ f₁ g₁ h₁ x₁ y₁ hg₁)).comp
        (productTensorKernelChart (M := M) x₀ x₁).toLinearMap := by
  apply LinearMap.ext
  intro q
  have h := LinearMap.congr_fun
    (productTensorQuotientChart_naturality (M := M) A₀ A₁ B₀ B₁ f₀ f₁ g₀ g₁ h₀ h₁) (q : _)
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst h
  · apply Subtype.ext
    exact congrArg Prod.snd h

end MathlibExt.ProductRelationCoefficient

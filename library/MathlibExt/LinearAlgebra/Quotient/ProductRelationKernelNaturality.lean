/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.ProductRelationPresentationNaturality

/-!
# Actual product coefficient kernel charts retain original presentation naturality

An actual presentation map intertwining the original coefficient End
actions sends the original quotient coefficient kernel into its target
kernel. The original native quotient product chart identifies the product
kernel map with the two actual component kernel maps.

No generic Ext-kernel API or expected kernel comparison is introduced.
The original coefficient classes and actual zero equations are retained.

Source: derived here.
-/

@[expose] public noncomputable section

universe uR vP vQ vN vL

namespace MathlibExt.ProductRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [CommRing R]
variable {P P₀ P₁ : Type vP} [AddCommGroup P] [AddCommGroup P₀] [AddCommGroup P₁]
  [Module R P] [Module R P₀] [Module R P₁]
variable {Q Q₀ Q₁ : Type vQ} [AddCommGroup Q] [AddCommGroup Q₀] [AddCommGroup Q₁]
  [Module R Q] [Module R Q₀] [Module R Q₁]
variable {N N₀ N₁ : Type vN} [AddCommGroup N] [AddCommGroup N₀] [AddCommGroup N₁]
  [Module R N] [Module R N₀] [Module R N₁]
variable {L L₀ L₁ : Type vL} [AddCommGroup L] [AddCommGroup L₀] [AddCommGroup L₁]
  [Module R L] [Module R L₀] [Module R L₁]

/-- **The actual presentation quotient map retains the original coefficient kernel.**

**Local data.** Fix a commutative ring R and R-modules P,Q,N,L in the declared universes. Let
A:P→ₗ[R]N, B:Q→ₗ[R]L, f:P→ₗ[R]Q, g:N→ₗ[R]L and h:g∘A=B∘f. Take x∈relationEndPairs A,
y∈relationEndPairs B with hg:g∘coefficientEnd x=coefficientEnd y∘g. Let bar
g=presentationQuotientMap A B f g h; K_g is its displayed native coefficient-kernel restriction. The
declared universe levels of R,P,Q,N,L are independent.

For \(gA=Bf\), \(gb_x=b_yg\), the map \([n]\mapsto[g(n)]\) sends \(\ker\bar b_x\) into \(\ker\bar
b_y\).

**Context.** The actual quotient action square is proved by the published original presentation-map
API; no desired target kernel condition is assumed.

Source: derived here.
-/
def presentationCoefficientKernelMap (A : P →ₗ[R] N) (B : Q →ₗ[R] L)
    (f : P →ₗ[R] Q) (g : N →ₗ[R] L) (h : g.comp A = B.comp f)
    (x : relationEndPairs A) (y : relationEndPairs B)
    (hg : g.comp (coefficientEnd x) = (coefficientEnd y).comp g) :
    (relationQuotientEnd x).ker →ₗ[R] (relationQuotientEnd y).ker :=
  ((presentationQuotientMap A B f g h).domRestrict (relationQuotientEnd x).ker).codRestrict
    (relationQuotientEnd y).ker (by
      intro q
      change relationQuotientEnd y (presentationQuotientMap A B f g h q) = 0
      have hq := LinearMap.congr_fun (presentationQuotientMap_action A B f g h x y hg) (q : _)
      change presentationQuotientMap A B f g h (relationQuotientEnd x q) =
        relationQuotientEnd y (presentationQuotientMap A B f g h q) at hq
      rw [q.property,map_zero] at hq
      exact hq.symm)

/-- **The actual coefficient kernel map retains the original quotient class value.**

**Local data.** Fix a commutative ring R and R-modules P,Q,N,L in the declared universes. Let
A:P→ₗ[R]N, B:Q→ₗ[R]L, f:P→ₗ[R]Q, g:N→ₗ[R]L and h:g∘A=B∘f. Take x∈relationEndPairs A,
y∈relationEndPairs B with hg:g∘coefficientEnd x=coefficientEnd y∘g. Let bar
g=presentationQuotientMap A B f g h; K_g is its displayed native coefficient-kernel restriction. The
declared universe levels of R,P,Q,N,L are independent. Fix q∈ker(relationQuotientEnd x), with
underlying class in N/range A; bar g(q) is the displayed target class in L/range B.

Its underlying original class is \(\bar g(q)\).

**Context.** This is the native restriction value of the original presentation quotient map, with
the source and target coefficient kernels unchanged.

Source: derived here.
-/
@[simp] theorem presentationCoefficientKernelMap_value (A : P →ₗ[R] N) (B : Q →ₗ[R] L)
    (f : P →ₗ[R] Q) (g : N →ₗ[R] L) (h : g.comp A = B.comp f)
    (x : relationEndPairs A) (y : relationEndPairs B)
    (hg : g.comp (coefficientEnd x) = (coefficientEnd y).comp g) (q : (relationQuotientEnd x).ker) :
    (presentationCoefficientKernelMap A B f g h x y hg q : L ⧸ LinearMap.range B) =
      presentationQuotientMap A B f g h q := rfl

/-- **Actual component coefficient End squares give the original product End square.**

**Local data.** Fix a commutative ring R and the stated R-modules P_i,Q_i,N_i,L_i. Let
A_i:P_i→ₗ[R]N_i, B_i:Q_i→ₗ[R]L_i, g_i:N_i→ₗ[R]L_i, x_i∈relationEndPairs A_i and y_i∈relationEndPairs
B_i. Assume precisely hg_i:g_i∘coefficientEnd x_i=coefficientEnd y_i∘g_i. No component presentation
map f_i is a hypothesis of this declaration. The two P_i carriers share vP, the two Q_i share vQ,
the two N_i share vN and the two L_i share vL; these four universe levels and the ring level are
independent.

If \(g_ib_{x_i}=b_{y_i}g_i\), then \((g_0\times g_1)b_{x_0\times x_1}=b_{y_0\times y_1}(g_0\times
g_1)\).

**Context.** The original coefficient product Ends and maps are native prodMap values; the actual
component squares retain their original order.

Source: derived here.
-/
theorem productCoefficient_square {A₀ : P₀ →ₗ[R] N₀} {A₁ : P₁ →ₗ[R] N₁}
    {B₀ : Q₀ →ₗ[R] L₀} {B₁ : Q₁ →ₗ[R] L₁} (g₀ : N₀ →ₗ[R] L₀) (g₁ : N₁ →ₗ[R] L₁)
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁)
    (y₀ : relationEndPairs B₀) (y₁ : relationEndPairs B₁)
    (h₀ : g₀.comp (coefficientEnd x₀) = (coefficientEnd y₀).comp g₀)
    (h₁ : g₁.comp (coefficientEnd x₁) = (coefficientEnd y₁).comp g₁) :
    (g₀.prodMap g₁).comp (coefficientEnd (productRelationPair x₀ x₁)) =
      (coefficientEnd (productRelationPair y₀ y₁)).comp (g₀.prodMap g₁) := by
  apply LinearMap.ext
  intro n
  apply Prod.ext
  · exact LinearMap.congr_fun h₀ n.1
  · exact LinearMap.congr_fun h₁ n.2

/-- **The actual coefficient kernel product charts retain presentation naturality.**

**Local data.** Fix a commutative ring R and the stated R-modules P_i,Q_i,N_i,L_i. Let
A_i:P_i→ₗ[R]N_i, B_i:Q_i→ₗ[R]L_i, f_i:P_i→ₗ[R]Q_i, g_i:N_i→ₗ[R]L_i with h_i:g_i∘A_i=B_i∘f_i. For
kernel statements take x_i∈relationEndPairs A_i, y_i∈relationEndPairs B_i and
hg_i:g_i∘coefficientEnd x_i=coefficientEnd y_i∘g_i. Put c_A=productQuotientChart A_0 A_1 and
c_B=productQuotientChart B_0 B_1. The two P_i carriers share vP, the two Q_i share vQ, the two N_i
share vN and the two L_i share vL; these four universe levels and the ring level are independent.
Define \(c_{K,A}\) and \(c_{K,B}\) to be productCoefficientKernelChart x_0 x_1 and
productCoefficientKernelChart y_0 y_1. Define \(K_{g_i}:\ker(\operatorname{relationQuotientEnd} x_i)
\to_R \ker(\operatorname{relationQuotientEnd} y_i)\) to be presentationCoefficientKernelMap A_i B_i
f_i g_i h_i x_i y_i hg_i. Define \(K_{g_0,g_1}\) by that same actual constructor on the product
data, using the proved productPresentation_square and productCoefficient_square and the original
productRelationPair coefficients.

One has \(c_{K,B}K_{g_0,g_1}=(K_{g_0}\times K_{g_1})c_{K,A}\) for the original component
presentation and coefficient End squares.

**Context.** Both actual kernel maps are restrictions of original presentation quotient maps. The
native original quotient product chart naturality retains their actual component values, without an
expected kernel comparison premise.

Source: derived here.
-/
theorem productCoefficientKernelChart_naturality (A₀ : P₀ →ₗ[R] N₀) (A₁ : P₁ →ₗ[R] N₁)
    (B₀ : Q₀ →ₗ[R] L₀) (B₁ : Q₁ →ₗ[R] L₁) (f₀ : P₀ →ₗ[R] Q₀) (f₁ : P₁ →ₗ[R] Q₁)
    (g₀ : N₀ →ₗ[R] L₀) (g₁ : N₁ →ₗ[R] L₁)
    (h₀ : g₀.comp A₀ = B₀.comp f₀) (h₁ : g₁.comp A₁ = B₁.comp f₁)
    (x₀ : relationEndPairs A₀) (x₁ : relationEndPairs A₁)
    (y₀ : relationEndPairs B₀) (y₁ : relationEndPairs B₁)
    (hg₀ : g₀.comp (coefficientEnd x₀) = (coefficientEnd y₀).comp g₀)
    (hg₁ : g₁.comp (coefficientEnd x₁) = (coefficientEnd y₁).comp g₁) :
    (productCoefficientKernelChart y₀ y₁).toLinearMap.comp
      (presentationCoefficientKernelMap (A₀.prodMap A₁) (B₀.prodMap B₁) (f₀.prodMap f₁)
        (g₀.prodMap g₁) (productPresentation_square A₀ A₁ B₀ B₁ f₀ f₁ g₀ g₁ h₀ h₁)
        (productRelationPair x₀ x₁) (productRelationPair y₀ y₁)
        (productCoefficient_square g₀ g₁ x₀ x₁ y₀ y₁ hg₀ hg₁)) =
    ((presentationCoefficientKernelMap A₀ B₀ f₀ g₀ h₀ x₀ y₀ hg₀).prodMap
      (presentationCoefficientKernelMap A₁ B₁ f₁ g₁ h₁ x₁ y₁ hg₁)).comp
        (productCoefficientKernelChart x₀ x₁).toLinearMap := by
  apply LinearMap.ext
  intro q
  have h := LinearMap.congr_fun
    (productQuotientChart_naturality A₀ A₁ B₀ B₁ f₀ f₁ g₀ g₁ h₀ h₁) (q : _)
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst h
  · apply Subtype.ext
    exact congrArg Prod.snd h

end MathlibExt.ProductRelationCoefficient

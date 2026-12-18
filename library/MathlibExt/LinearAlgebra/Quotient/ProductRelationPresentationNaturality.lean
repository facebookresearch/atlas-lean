/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.ProductRelationTensorChart
public import MathlibExt.LinearAlgebra.Quotient.RelationPresentationCoefficientMaps

/-!
# Actual product quotient charts retain component presentation maps

Two actual presentation squares give their native product presentation
square. The original coefficient quotient map retains both component
quotient maps under the actual product chart. The original tensor
coefficient quotient map retains both component tensor maps under the
actual tensor product chart, with all original representatives unchanged.

No coefficient flatness, presentation isomorphism or desired tensor
comparison is assumed; the actual component maps supply both squares.

Source: derived here.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe uR vM vP₀ vP₁ vQ₀ vQ₁ vN₀ vN₁ vL₀ vL₁

namespace MathlibExt.ProductRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [CommRing R]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P₀ : Type vP₀} [AddCommGroup P₀] [Module R P₀]
variable {P₁ : Type vP₁} [AddCommGroup P₁] [Module R P₁]
variable {Q₀ : Type vQ₀} [AddCommGroup Q₀] [Module R Q₀]
variable {Q₁ : Type vQ₁} [AddCommGroup Q₁] [Module R Q₁]
variable {N₀ : Type vN₀} [AddCommGroup N₀] [Module R N₀]
variable {N₁ : Type vN₁} [AddCommGroup N₁] [Module R N₁]
variable {L₀ : Type vL₀} [AddCommGroup L₀] [Module R L₀]
variable {L₁ : Type vL₁} [AddCommGroup L₁] [Module R L₁]

/-- **Actual component presentation squares give the original product presentation square.**

**Local data.** Fix a commutative ring R and the stated R-modules P_i,Q_i,N_i,L_i. Let
A_i:P_i→ₗ[R]N_i, B_i:Q_i→ₗ[R]L_i, f_i:P_i→ₗ[R]Q_i, g_i:N_i→ₗ[R]L_i with h_i:g_i∘A_i=B_i∘f_i.

If \(g_iA_i=B_if_i\), then \((g_0\times g_1)(A_0\times A_1) =(B_0\times B_1)(f_0\times f_1)\).

**Context.** Native prodMap retains all four original coefficient and relation maps, with
independent component module universes.

Source: derived here.
-/
theorem productPresentation_square (A₀ : P₀ →ₗ[R] N₀) (A₁ : P₁ →ₗ[R] N₁)
    (B₀ : Q₀ →ₗ[R] L₀) (B₁ : Q₁ →ₗ[R] L₁) (f₀ : P₀ →ₗ[R] Q₀) (f₁ : P₁ →ₗ[R] Q₁)
    (g₀ : N₀ →ₗ[R] L₀) (g₁ : N₁ →ₗ[R] L₁)
    (h₀ : g₀.comp A₀ = B₀.comp f₀) (h₁ : g₁.comp A₁ = B₁.comp f₁) :
    (g₀.prodMap g₁).comp (A₀.prodMap A₁) = (B₀.prodMap B₁).comp (f₀.prodMap f₁) := by
  apply LinearMap.ext
  intro p
  apply Prod.ext
  · exact LinearMap.congr_fun h₀ p.1
  · exact LinearMap.congr_fun h₁ p.2

/-- **The actual product quotient chart retains both original presentation quotient maps.**

**Local data.** Fix a commutative ring R and the stated R-modules P_i,Q_i,N_i,L_i. Let
A_i:P_i→ₗ[R]N_i, B_i:Q_i→ₗ[R]L_i, f_i:P_i→ₗ[R]Q_i, g_i:N_i→ₗ[R]L_i with h_i:g_i∘A_i=B_i∘f_i. For
kernel statements take x_i∈relationEndPairs A_i, y_i∈relationEndPairs B_i and
hg_i:g_i∘coefficientEnd x_i=coefficientEnd y_i∘g_i. Put c_A=productQuotientChart A_0 A_1 and
c_B=productQuotientChart B_0 B_1. Put \(C_{A_i}=N_i/\operatorname{range} A_i\) and
\(C_{B_i}=L_i/\operatorname{range} B_i\). Define \(\bar g_i:C_{A_i}\to_R C_{B_i}\) to be
presentationQuotientMap A_i B_i f_i g_i h_i. Define \(\bar g_{0,1}\) by the same constructor on the
product presentations, \(f_0\times f_1,g_0\times g_1\), and the proved productPresentation_square.
Its source and target are the original product quotients on which \(c_A,c_B\) act.

One has \(c_B\bar g_{0,1}=(\bar g_0\times\bar g_1)c_A\).

**Context.** The product presentation square is proved from the actual component squares; all
original quotient classes retain their component maps.

Source: derived here.
-/
theorem productQuotientChart_naturality (A₀ : P₀ →ₗ[R] N₀) (A₁ : P₁ →ₗ[R] N₁)
    (B₀ : Q₀ →ₗ[R] L₀) (B₁ : Q₁ →ₗ[R] L₁) (f₀ : P₀ →ₗ[R] Q₀) (f₁ : P₁ →ₗ[R] Q₁)
    (g₀ : N₀ →ₗ[R] L₀) (g₁ : N₁ →ₗ[R] L₁)
    (h₀ : g₀.comp A₀ = B₀.comp f₀) (h₁ : g₁.comp A₁ = B₁.comp f₁) :
    (productQuotientChart B₀ B₁).toLinearMap.comp
      (presentationQuotientMap (A₀.prodMap A₁) (B₀.prodMap B₁) (f₀.prodMap f₁)
        (g₀.prodMap g₁) (productPresentation_square A₀ A₁ B₀ B₁ f₀ f₁ g₀ g₁ h₀ h₁)) =
    ((presentationQuotientMap A₀ B₀ f₀ g₀ h₀).prodMap
      (presentationQuotientMap A₁ B₁ f₁ g₁ h₁)).comp (productQuotientChart A₀ A₁).toLinearMap := by
  apply LinearMap.ext
  intro q
  obtain ⟨n,rfl⟩ := (LinearMap.range (A₀.prodMap A₁)).mkQ_surjective q
  rfl

/-- **The actual tensor product quotient chart retains component tensor presentation maps.**

**Local data.** Fix a commutative ring R and the stated R-modules P_i,Q_i,N_i,L_i. Let
A_i:P_i→ₗ[R]N_i, B_i:Q_i→ₗ[R]L_i, f_i:P_i→ₗ[R]Q_i, g_i:N_i→ₗ[R]L_i with h_i:g_i∘A_i=B_i∘f_i. For
kernel statements take x_i∈relationEndPairs A_i, y_i∈relationEndPairs B_i and
hg_i:g_i∘coefficientEnd x_i=coefficientEnd y_i∘g_i. Put c_A=productQuotientChart A_0 A_1 and
c_B=productQuotientChart B_0 B_1; tensor statements additionally fix an R-module M and use the
actual tensor chart c_{M,A},c_{M,B} and tensorPresentationMap. For any one of these presentations
\(D:P_D\to_R N_D\), put \(Q_{M,D}=(M\otimes_R N_D)/\operatorname{range} (1_M\otimes
(\operatorname{range} D).\mathrm{subtype})\). Define \(T_{g_i}:Q_{M,A_i}\to_R Q_{M,B_i}\) to be
tensorPresentationMap M A_i B_i f_i g_i h_i. Define \(T_{g_0,g_1}\) by the same constructor on the
product presentations and the proved productPresentation_square. Define \(c_{M,A}\) and \(c_{M,B}\)
to be productTensorQuotientChart M A_0 A_1 and productTensorQuotientChart M B_0 B_1.

One has \(c_{M,B}T_{g_0,g_1}=(T_{g_0}\times T_{g_1})c_{M,A}\).

**Context.** Original component presentation squares supply the actual coefficient quotient maps.
Native product tensor charts retain all original pure tensor classes.

Source: derived here.
-/
theorem productTensorQuotientChart_naturality (A₀ : P₀ →ₗ[R] N₀) (A₁ : P₁ →ₗ[R] N₁)
    (B₀ : Q₀ →ₗ[R] L₀) (B₁ : Q₁ →ₗ[R] L₁) (f₀ : P₀ →ₗ[R] Q₀) (f₁ : P₁ →ₗ[R] Q₁)
    (g₀ : N₀ →ₗ[R] L₀) (g₁ : N₁ →ₗ[R] L₁)
    (h₀ : g₀.comp A₀ = B₀.comp f₀) (h₁ : g₁.comp A₁ = B₁.comp f₁) :
    (productTensorQuotientChart M B₀ B₁).toLinearMap.comp
      (tensorPresentationMap M (A₀.prodMap A₁) (B₀.prodMap B₁) (f₀.prodMap f₁)
        (g₀.prodMap g₁) (productPresentation_square A₀ A₁ B₀ B₁ f₀ f₁ g₀ g₁ h₀ h₁)) =
    ((tensorPresentationMap M A₀ B₀ f₀ g₀ h₀).prodMap
      (tensorPresentationMap M A₁ B₁ f₁ g₁ h₁)).comp
        (productTensorQuotientChart M A₀ A₁).toLinearMap := by
  let J := TensorCoefficientQuotient.coefficientRange M (LinearMap.range (A₀.prodMap A₁))
  apply LinearMap.ext
  intro q
  obtain ⟨t,rfl⟩ := J.mkQ_surjective q
  have h : ((productTensorQuotientChart M B₀ B₁).toLinearMap.comp
      (tensorPresentationMap M (A₀.prodMap A₁) (B₀.prodMap B₁) (f₀.prodMap f₁)
        (g₀.prodMap g₁) (productPresentation_square A₀ A₁ B₀ B₁ f₀ f₁ g₀ g₁ h₀ h₁))).comp J.mkQ =
    (((tensorPresentationMap M A₀ B₀ f₀ g₀ h₀).prodMap
      (tensorPresentationMap M A₁ B₁ f₁ g₁ h₁)).comp
        (productTensorQuotientChart M A₀ A₁).toLinearMap).comp J.mkQ := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro m
    apply LinearMap.ext
    intro n
    simp only [LinearMap.comp_apply,Submodule.mkQ_apply,tensorPresentationMap,
      TensorCoefficientQuotient.coefficientQuotientMap_mk,LinearMap.lTensor_tmul,
      LinearMap.prodMap_apply,productTensorQuotientChart_mk_tmul]
  exact LinearMap.congr_fun h t

end MathlibExt.ProductRelationCoefficient

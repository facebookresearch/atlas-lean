/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveCokernelComparison
public import MathlibExt.CategoryTheory.Abelian.RightDerived.NativeZeroConnectingCoefficients

/-!
# Coefficient-natural original injective-cokernel charts

An arbitrary natural transformation $\alpha:F\to G$ gives the actual
cokernel map induced by its square on the original projection $S.g$.
The normalized native connecting square implies
$Q(\alpha);\kappa_G=\kappa_F;R^1\alpha_{S_1}$.

For injective $S_2$, both charts are earned isomorphisms. Thus the actual
coefficient map on the mapped cokernels is the original $R^1\alpha$,
conjugated by those charts. Equality, zero, epicity and invertibility can be
tested in either presentation. No coefficient component or derived map is
assumed invertible for construction or naturality.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G] [PreservesFiniteLimits H]

/-- **Coefficients give an actual mapped cokernel map.** The natural square
$F(S.g);\alpha_{S_3}=\alpha_{S_2};G(S.g)$ induces
$Q(\alpha):\operatorname{coker}F(S.g)\to\operatorname{coker}G(S.g)$.

Source: derived here. -/
def nativeInjectiveCokernelCoefficient (α : F ⟶ G) (S : ShortComplex C) :
    cokernel (F.map S.g) ⟶ cokernel (G.map S.g) :=
  cokernel.map _ _ (α.app S.X₂) (α.app S.X₃) (α.naturality S.g)

/-- **The coefficient quotient retains the original projection square.**
$\pi_F;Q(\alpha)=\alpha_{S_3};\pi_G$.

Source: derived here. -/
@[reassoc (attr := simp)]
lemma nativeInjectiveCokernelCoefficient_projection
    (α : F ⟶ G) (S : ShortComplex C) :
    cokernel.π (F.map S.g) ≫ nativeInjectiveCokernelCoefficient α S =
      α.app S.X₃ ≫ cokernel.π (G.map S.g) :=
  cokernel.π_desc _ _ _

/-- **The identity coefficient gives the actual quotient identity.**
$Q(\mathrm{id}_F)=\mathrm{id}_{\operatorname{coker}F(S.g)}$.

Source: derived here. -/
@[simp]
lemma nativeInjectiveCokernelCoefficient_id (F : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] (S : ShortComplex C) :
    nativeInjectiveCokernelCoefficient (𝟙 F) S = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (F.map S.g))).1
  simp only [nativeInjectiveCokernelCoefficient_projection, NatTrans.id_app,
    Category.id_comp, Category.comp_id]

/-- **Composing coefficients composes the original quotient maps.**
$Q(\alpha;\beta)=Q(\alpha);Q(\beta)$.

Source: derived here. -/
@[reassoc]
lemma nativeInjectiveCokernelCoefficient_comp (α : F ⟶ G) (β : G ⟶ H)
    (S : ShortComplex C) :
    nativeInjectiveCokernelCoefficient (α ≫ β) S =
      nativeInjectiveCokernelCoefficient α S ≫ nativeInjectiveCokernelCoefficient β S := by
  apply (cancel_epi (cokernel.π (F.map S.g))).1
  simp only [nativeInjectiveCokernelCoefficient_projection,
    nativeInjectiveCokernelCoefficient_projection_assoc, NatTrans.comp_app, Category.assoc]

/-- **The earned comparison is coefficient-natural.** For every actual short
exact $S$, $Q(\alpha);\kappa_G=\kappa_F;R^1\alpha_{S_1}$.
The proof uses the original projection and normalized native connecting square.

Source: derived here. -/
@[reassoc]
lemma nativeInjectiveCokernelComparison_coefficient (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) :
    nativeInjectiveCokernelCoefficient α S ≫ G.nativeInjectiveCokernelComparison S hS =
      F.nativeInjectiveCokernelComparison S hS ≫ (NatTrans.rightDerived α 1).app S.X₁ := by
  apply (cancel_epi (cokernel.π (F.map S.g))).1
  calc
    _ = α.app S.X₃ ≫ G.nativeRightDerivedZeroConnecting S hS := by
      rw [← Category.assoc, nativeInjectiveCokernelCoefficient_projection,
        Category.assoc, G.nativeInjectiveCokernelComparison_projection]
    _ = F.nativeRightDerivedZeroConnecting S hS ≫
        (NatTrans.rightDerived α 1).app S.X₁ :=
      nativeRightDerivedZeroConnecting_coefficient α S hS
    _ = _ := by rw [← Category.assoc, F.nativeInjectiveCokernelComparison_projection]

/-- **Injective-middle charts identify the actual first-derived coefficient.**
For injective $S_2$,
$R^1\alpha_{S_1}=\kappa_F^{-1};Q(\alpha);\kappa_G$.

Source: derived here. -/
lemma rightDerivedOne_coefficient_eq_nativeCokernel (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂] :
    (NatTrans.rightDerived α 1).app S.X₁ =
      (F.nativeInjectiveCokernelIso S hS).inv ≫
        nativeInjectiveCokernelCoefficient α S ≫ (G.nativeInjectiveCokernelIso S hS).hom := by
  apply (cancel_epi (F.nativeInjectiveCokernelIso S hS).hom).1
  calc
    _ = nativeInjectiveCokernelCoefficient α S ≫
        (G.nativeInjectiveCokernelIso S hS).hom := by
      simpa only [nativeInjectiveCokernelIso_hom] using
        (nativeInjectiveCokernelComparison_coefficient α S hS).symm
    _ = _ := by simp only [← Category.assoc, Iso.hom_inv_id_assoc]

/-- **The original quotient coefficient is the conjugate of $R^1\alpha$.**
For injective $S_2$, $Q(\alpha)=\kappa_F;R^1\alpha_{S_1};\kappa_G^{-1}$.

Source: derived here. -/
lemma nativeInjectiveCokernelCoefficient_eq_rightDerivedOne (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂] :
    nativeInjectiveCokernelCoefficient α S = (F.nativeInjectiveCokernelIso S hS).hom ≫
      (NatTrans.rightDerived α 1).app S.X₁ ≫ (G.nativeInjectiveCokernelIso S hS).inv := by
  apply (cancel_mono (G.nativeInjectiveCokernelIso S hS).hom).1
  calc
    _ = (F.nativeInjectiveCokernelIso S hS).hom ≫
        (NatTrans.rightDerived α 1).app S.X₁ := by
      simpa only [nativeInjectiveCokernelIso_hom] using
        nativeInjectiveCokernelComparison_coefficient α S hS
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Zero first-derived coefficients are detected by the original quotient.**
For injective $S_2$, $R^1\alpha_{S_1}=0\iff Q(\alpha)=0$.

Source: derived here. -/
lemma rightDerivedOne_coefficient_eq_zero_iff (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂] :
    (NatTrans.rightDerived α 1).app S.X₁ = 0 ↔
      nativeInjectiveCokernelCoefficient α S = 0 := by
  constructor
  · intro h
    rw [nativeInjectiveCokernelCoefficient_eq_rightDerivedOne α S hS, h, zero_comp, comp_zero]
  · intro h
    rw [rightDerivedOne_coefficient_eq_nativeCokernel α S hS, h, zero_comp, comp_zero]

/-- **Equality of first-derived coefficients is an original quotient equality.**
For injective $S_2$,
$R^1\alpha_{S_1}=R^1\beta_{S_1}\iff Q(\alpha)=Q(\beta)$.

Source: derived here. -/
lemma rightDerivedOne_coefficient_eq_iff (α β : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂] :
    (NatTrans.rightDerived α 1).app S.X₁ = (NatTrans.rightDerived β 1).app S.X₁ ↔
      nativeInjectiveCokernelCoefficient α S = nativeInjectiveCokernelCoefficient β S := by
  constructor
  · intro h
    rw [nativeInjectiveCokernelCoefficient_eq_rightDerivedOne α S hS,
      nativeInjectiveCokernelCoefficient_eq_rightDerivedOne β S hS, h]
  · intro h
    rw [rightDerivedOne_coefficient_eq_nativeCokernel α S hS,
      rightDerivedOne_coefficient_eq_nativeCokernel β S hS, h]

end CategoryTheory.Functor

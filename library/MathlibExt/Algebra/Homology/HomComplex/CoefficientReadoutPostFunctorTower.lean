/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutPostFunctorKernels

/-!
# Ordered native postfunctor readout and image composition

Two exact additive postfunctors retain the actual native comparison maps in their
composition order. The corresponding original-kernel image factors compose
through the existing native range-kernel isomorphism of the intermediate readout.
These equalities concern the original class and specified image maps; no new
comparison or group-isomorphism factory is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD uE vE uB vB

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {B : Type uB} [Category.{vB} B] [Abelian B]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ)
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (H : E ⥤ B) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (P : C) (K : CochainComplex C ℤ) (n : ℤ)

/-- **The actual direct postfunctor tower retains the native comparison order.**
Fix abelian $C,D,E,B$ with eight independent object and Hom worlds, additive
$\Phi,\Psi:C\to D$, native $\tau$, additive exact $G:D\to E$, $H:E\to B$,
arbitrary original $P$, integer complex $K$, $n\in\mathbb Z$ and original $x$.
Let $h_G=c_{G,\Psi K}^{-1};H^n(m_{\Psi,G})$ and
$h_H=c_{H,\Psi;G,K}^{-1};H^n(m_{\Psi;G,H})$ be the existing native maps.
Then $r_{\tau(G;H)}(x)=H(G(r_\tau(x)));H(h_G);h_H$.
The two actual native readout comparisons prove this ordered equation; no original
coefficient exactness, source projectivity or supplied tower square is assumed.

Source: derived here. -/
lemma coefficientHomologyReadout_postFunctor_tower
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout (Φ ⋙ (G ⋙ H)) (Ψ ⋙ (G ⋙ H))
        (Functor.whiskerRight τ (G ⋙ H)) P K n x =
      (H.map (G.map (coefficientHomologyReadout Φ Ψ τ P K n x)) ≫
        H.map (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n)) ≫
        ((((((Ψ ⋙ G).mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso H).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl ((Ψ ⋙ G) ⋙ H)) (.up ℤ)).hom.app K) n) := by
  have h := coefficientHomologyReadout_postFunctor (Φ ⋙ G) (Ψ ⋙ G)
    (Functor.whiskerRight τ G) H P K n x
  change coefficientHomologyReadout (Φ ⋙ (G ⋙ H)) (Ψ ⋙ (G ⋙ H))
      (Functor.whiskerRight τ (G ⋙ H)) P K n x =
    (H.map (coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x) ≫
      (((((Ψ ⋙ G).mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso H).inv) ≫
      HomologicalComplex.homologyMap
        ((Functor.mapHomologicalComplexCompIso (Iso.refl ((Ψ ⋙ G) ⋙ H)) (.up ℤ)).hom.app K) n at h
  rw [coefficientHomologyReadout_postFunctor Φ Ψ τ G P K n x] at h
  simpa only [H.map_comp, Category.assoc] using h

/-- **The actual native postfunctor image factors compose through the intermediate range-kernel map.**
For abelian $C,D,E,B$ with eight independent worlds, additive $\Phi,\Psi$,
native $\tau$, additive exact $G:D\to E$ and $H:E\to B$, arbitrary $P$,
integer $K$ and $n\in\mathbb Z$, the $H$ factor after the inverse native
intermediate range-kernel isomorphism and the $G$ factor equals the direct
$(G;H)$ factor. The intermediate isomorphism is the existing native quotient
by the $r_{\tau G}$ kernel onto its actual range. Each original quotient
generator maps to the same direct compared image, without fullness or faithfulness.

Source: derived here. -/
lemma coefficientReadout_postFunctor_range_factor_composition :
    (coefficientReadout_postFunctor_range_factor (Φ ⋙ G) (Ψ ⋙ G)
        (Functor.whiskerRight τ G) H P K n).comp
        ((QuotientAddGroup.quotientKerEquivRange
          (coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n)).symm
          .toAddMonoidHom.comp (coefficientReadout_postFunctor_range_factor Φ Ψ τ G P K n)) =
      coefficientReadout_postFunctor_range_factor Φ Ψ τ (G ⋙ H) P K n := by
  apply AddMonoidHom.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro x
  change coefficientReadout_postFunctor_range_factor (Φ ⋙ G) (Ψ ⋙ G)
      (Functor.whiskerRight τ G) H P K n
      ((QuotientAddGroup.quotientKerEquivRange
        (coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n)).symm
        ((coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G)
          (Functor.whiskerRight τ G) P K n).rangeRestrict x)) = _
  have hx : (QuotientAddGroup.quotientKerEquivRange
      (coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n)).symm
        ((coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G)
          (Functor.whiskerRight τ G) P K n).rangeRestrict x) = QuotientAddGroup.mk x :=
    (QuotientAddGroup.quotientKerEquivRange
      (coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n)).symm_apply_apply
      (QuotientAddGroup.mk x)
  rw [hx]
  rfl

end CochainComplex.HomComplex

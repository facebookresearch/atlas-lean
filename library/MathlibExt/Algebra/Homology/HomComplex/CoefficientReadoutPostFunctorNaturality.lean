/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutPostFunctorComparison

/-!
# Actual postfunctor coefficient-transformation naturality

The existing native short-complex homology map for a transformation between exact
functors identifies its ordinary homology component through the actual comparison
isomorphisms. Applying this primitive law to the original readout gives the
postfunctor coefficient square for an arbitrary transformation, including
noninvertible transformations. No desired comparison square is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (Ψ : C ⥤ D) [Ψ.Additive]
  (G H : D ⥤ E) [G.Additive] [H.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (α : G ⟶ H) (K : CochainComplex C ℤ) (n : ℤ)

local instance : G.PreservesHomology := exactCoefficientPreservesHomology G
local instance : H.PreservesHomology := exactCoefficientPreservesHomology H

/-- **The actual native homology comparison is natural in an arbitrary postfunctor transformation.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Psi:C\to D$,
additive exact $G,H:D\to E$, actual $\alpha:G\to H$, integer complex $K$
and $n\in\mathbb Z$. Let $h_F=c_{F,\Psi K}^{-1};H^n(m_{\Psi,F})$ use
the native homology and mapped-complex comparisons. Then
$\alpha_{H^n(\Psi K)};h_H=h_G;H^n((\Psi\alpha)_K)$.
The native short-complex transformation homology formula proves this actual
characteristic without an invertibility or desired-square premise on $\alpha$.

Source: derived here. -/
lemma coefficientPostFunctor_comparison_natTrans :
    α.app (((Ψ.mapHomologicalComplex (.up ℤ)).obj K).homology n) ≫
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso H).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ H)) (.up ℤ)).hom.app K) n) =
      (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) ≫
        HomologicalComplex.homologyMap
          (((Functor.whiskerLeft Ψ α).mapHomologicalComplex (.up ℤ)).app K) n := by
  change α.app (((Ψ.mapHomologicalComplex (.up ℤ)).obj K).homology n) ≫
      (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso H).inv ≫
        HomologicalComplex.homologyMap
          (𝟙 ((H.mapHomologicalComplex (.up ℤ)).obj ((Ψ.mapHomologicalComplex (.up ℤ)).obj K))) n) =
    (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
      HomologicalComplex.homologyMap
        (𝟙 ((G.mapHomologicalComplex (.up ℤ)).obj ((Ψ.mapHomologicalComplex (.up ℤ)).obj K))) n) ≫
      ShortComplex.homologyMap ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapNatTrans α)
  simp only [HomologicalComplex.homologyMap_id, Category.comp_id]
  rw [ShortComplex.homologyMap_mapNatTrans, Iso.inv_hom_id_assoc]

variable (Φ : C ⥤ D) [Φ.Additive] (τ : Φ ⟶ Ψ)

/-- **The actual mapped original readout and both native comparison maps retain the coefficient square.**
For abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau:\Phi\to\Psi$, additive exact $G,H$, arbitrary actual
$\alpha:G\to H$, original $P$, integer $K$, $n\in\mathbb Z$ and $x$,
the native compared values satisfy
$G(r_\tau(x));h_G;H^n((\Psi\alpha)_K)=\alpha_{\Phi P};H(r_\tau(x));h_H$.
Naturality of $\alpha$ on the actual original morphism and the preceding native
homology characteristic prove the equation; no fullness or source projectivity is used.

Source: derived here. -/
lemma coefficientPostFunctor_mapped_readout_natTrans (P : C)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    (G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n)) ≫
        HomologicalComplex.homologyMap
          (((Functor.whiskerLeft Ψ α).mapHomologicalComplex (.up ℤ)).app K) n =
      α.app (Φ.obj P) ≫ (H.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso H).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ H)) (.up ℤ)).hom.app K) n)) := by
  let hG := ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
    HomologicalComplex.homologyMap
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n
  let hH := ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso H).inv ≫
    HomologicalComplex.homologyMap
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ H)) (.up ℤ)).hom.app K) n
  let b := HomologicalComplex.homologyMap
    (((Functor.whiskerLeft Ψ α).mapHomologicalComplex (.up ℤ)).app K) n
  have hb : α.app (((Ψ.mapHomologicalComplex (.up ℤ)).obj K).homology n) ≫ hH = hG ≫ b :=
    coefficientPostFunctor_comparison_natTrans Ψ G H α K n
  change (G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ hG) ≫ b =
    α.app (Φ.obj P) ≫ (H.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ hH)
  calc
    (G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ hG) ≫ b =
        G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ (hG ≫ b) := Category.assoc _ _ _
    _ = G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫
        (α.app (((Ψ.mapHomologicalComplex (.up ℤ)).obj K).homology n) ≫ hH) := by rw [← hb]
    _ = (G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫
        α.app (((Ψ.mapHomologicalComplex (.up ℤ)).obj K).homology n)) ≫ hH :=
      (Category.assoc _ _ _).symm
    _ = (α.app (Φ.obj P) ≫ H.map (coefficientHomologyReadout Φ Ψ τ P K n x)) ≫ hH :=
      congrArg (fun f => f ≫ hH) (α.naturality (coefficientHomologyReadout Φ Ψ τ P K n x))
    _ = α.app (Φ.obj P) ≫ (H.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ hH) :=
      Category.assoc _ _ _

/-- **The actual postcomposed coefficient readouts retain arbitrary transformation naturality.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau$, additive exact $G,H$, arbitrary actual $\alpha:G\to H$,
original $P$, integer complex $K$, $n\in\mathbb Z$ and original $x$.
Then $r_{\tau G}(x);H^n((\Psi\alpha)_K)=\alpha_{\Phi P};r_{\tau H}(x)$.
The proved postfunctor normalization on both sides and the actual mapped-readout
square identify these exact readout maps, including noninvertible $\alpha$.

Source: derived here. -/
lemma coefficientHomologyReadout_postFunctor_natTrans (P : C)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x ≫
        HomologicalComplex.homologyMap
          (((Functor.whiskerLeft Ψ α).mapHomologicalComplex (.up ℤ)).app K) n =
      α.app (Φ.obj P) ≫
        coefficientHomologyReadout (Φ ⋙ H) (Ψ ⋙ H) (Functor.whiskerRight τ H) P K n x := by
  rw [coefficientHomologyReadout_postFunctor, coefficientHomologyReadout_postFunctor]
  simpa only [Category.assoc] using coefficientPostFunctor_mapped_readout_natTrans Ψ G H α K n Φ τ P x

end CochainComplex.HomComplex

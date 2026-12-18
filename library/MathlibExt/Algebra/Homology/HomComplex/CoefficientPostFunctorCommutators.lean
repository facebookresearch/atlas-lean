/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutPostFunctorPolynomials

/-!
# Actual ordered operator and commutator reflection under a postfunctor

The native homology comparison retains the order of two original target
operators. Additivity then transports their commutator. An exact faithful
postfunctor reflects commutation through the same actual invertible comparison,
without source projectivity, fullness or a commutation premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CochainComplex.HomComplex

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (Ψ : C ⥤ D) [Ψ.Additive] (G : D ⥤ E) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (θ η : Ψ ⟶ Ψ) (K : CochainComplex C ℤ) (n : ℤ)

local instance : G.PreservesHomology := exactCoefficientPreservesHomology G

private lemma postFunctor_ordered_operator_product :
    G.map (HomologicalComplex.homologyMap ((θ.mapHomologicalComplex (.up ℤ)).app K) n ≫
        HomologicalComplex.homologyMap ((η.mapHomologicalComplex (.up ℤ)).app K) n) ≫
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) =
      (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) ≫
        (HomologicalComplex.homologyMap
          (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n ≫
          HomologicalComplex.homologyMap
            (((Functor.whiskerRight η G).mapHomologicalComplex (.up ℤ)).app K) n) := by
  let T := HomologicalComplex.homologyMap ((θ.mapHomologicalComplex (.up ℤ)).app K) n
  let S := HomologicalComplex.homologyMap ((η.mapHomologicalComplex (.up ℤ)).app K) n
  let TG := HomologicalComplex.homologyMap
    (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n
  let SG := HomologicalComplex.homologyMap
    (((Functor.whiskerRight η G).mapHomologicalComplex (.up ℤ)).app K) n
  let h := ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
    HomologicalComplex.homologyMap
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n
  have ht : G.map T ≫ h = h ≫ TG := coefficientPostFunctor_operator_intertwining Ψ G θ K n
  have hs : G.map S ≫ h = h ≫ SG := coefficientPostFunctor_operator_intertwining Ψ G η K n
  change G.map (T ≫ S) ≫ h = h ≫ (TG ≫ SG)
  calc
    G.map (T ≫ S) ≫ h = (G.map T ≫ G.map S) ≫ h := by rw [G.map_comp]
    _ = G.map T ≫ (G.map S ≫ h) := Category.assoc _ _ _
    _ = G.map T ≫ (h ≫ SG) := congrArg (fun f => G.map T ≫ f) hs
    _ = (G.map T ≫ h) ≫ SG := (Category.assoc _ _ _).symm
    _ = (h ≫ TG) ≫ SG := congrArg (fun f => f ≫ SG) ht
    _ = h ≫ (TG ≫ SG) := Category.assoc _ _ _

/-- **The actual native postfunctor homology comparison transports the original commutator.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Psi:C\to D$,
additive exact $G:D\to E$, actual natural endomorphisms $\theta,\eta$,
integer complex $K$ and $n\in\mathbb Z$. Put $T=H^n(\theta_K)$,
$S=H^n(\eta_K)$, $T_G=H^n((\theta G)_K)$, $S_G=H^n((\eta G)_K)$ and
$h=c_{G,\Psi K}^{-1};H^n(m_{\Psi,G})$. Then
$G(T;S-S;T);h=h;(T_G;S_G-S_G;T_G)$.
The actual ordered products and native additivity prove the signed commutator law,
without an assumed commutation or source-projectivity premise.

Source: derived here. -/
lemma coefficientPostFunctor_commutator_intertwining :
    G.map (HomologicalComplex.homologyMap ((θ.mapHomologicalComplex (.up ℤ)).app K) n ≫
        HomologicalComplex.homologyMap ((η.mapHomologicalComplex (.up ℤ)).app K) n -
        HomologicalComplex.homologyMap ((η.mapHomologicalComplex (.up ℤ)).app K) n ≫
        HomologicalComplex.homologyMap ((θ.mapHomologicalComplex (.up ℤ)).app K) n) ≫
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) =
      (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) ≫
        (HomologicalComplex.homologyMap
          (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n ≫
          HomologicalComplex.homologyMap
            (((Functor.whiskerRight η G).mapHomologicalComplex (.up ℤ)).app K) n -
          HomologicalComplex.homologyMap
            (((Functor.whiskerRight η G).mapHomologicalComplex (.up ℤ)).app K) n ≫
          HomologicalComplex.homologyMap
            (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n) := by
  rw [G.map_sub, sub_comp, postFunctor_ordered_operator_product,
    postFunctor_ordered_operator_product, ← comp_sub]

/-- **An exact faithful postfunctor reflects actual commutation of the target homology operators.**
For abelian $C,D,E$ with six independent worlds, additive $\Psi$, additive
exact faithful $G$, actual $\theta,\eta:\Psi\to\Psi$, integer $K$ and
$n\in\mathbb Z$, the direct postcomposed operators commute if and only if
the original $H^n(\theta_K),H^n(\eta_K)$ commute. The actual comparison is
invertible; cancellation and faithfulness reflect its signed commutator zero.
No fullness or projectivity of any original or mapped source is assumed.

Source: derived here. -/
lemma coefficientPostFunctor_operators_commute_iff [G.Faithful] :
    HomologicalComplex.homologyMap
        (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n ≫
      HomologicalComplex.homologyMap
        (((Functor.whiskerRight η G).mapHomologicalComplex (.up ℤ)).app K) n =
    HomologicalComplex.homologyMap
        (((Functor.whiskerRight η G).mapHomologicalComplex (.up ℤ)).app K) n ≫
      HomologicalComplex.homologyMap
        (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n ↔
    HomologicalComplex.homologyMap ((θ.mapHomologicalComplex (.up ℤ)).app K) n ≫
      HomologicalComplex.homologyMap ((η.mapHomologicalComplex (.up ℤ)).app K) n =
    HomologicalComplex.homologyMap ((η.mapHomologicalComplex (.up ℤ)).app K) n ≫
      HomologicalComplex.homologyMap ((θ.mapHomologicalComplex (.up ℤ)).app K) n := by
  let t := HomologicalComplex.homologyMap ((θ.mapHomologicalComplex (.up ℤ)).app K) n
  let s := HomologicalComplex.homologyMap ((η.mapHomologicalComplex (.up ℤ)).app K) n
  let tg := HomologicalComplex.homologyMap
    (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n
  let sg := HomologicalComplex.homologyMap
    (((Functor.whiskerRight η G).mapHomologicalComplex (.up ℤ)).app K) n
  let h := ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
    HomologicalComplex.homologyMap
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n
  letI : IsIso (HomologicalComplex.homologyMap
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) := by
    infer_instance
  letI : IsIso h := by dsimp [h]; infer_instance
  have hc : G.map (t ≫ s - s ≫ t) ≫ h = h ≫ (tg ≫ sg - sg ≫ tg) :=
    coefficientPostFunctor_commutator_intertwining Ψ G θ η K n
  change tg ≫ sg = sg ≫ tg ↔ t ≫ s = s ≫ t
  constructor
  · intro he
    have hz := sub_eq_zero.mpr he
    rw [hz, comp_zero] at hc
    have hm : G.map (t ≫ s - s ≫ t) = 0 := by
      apply (cancel_mono h).1
      simpa only [zero_comp] using hc
    apply sub_eq_zero.mp
    apply G.map_injective
    simpa only [G.map_zero] using hm
  · intro he
    have hz := sub_eq_zero.mpr he
    rw [hz, G.map_zero, zero_comp] at hc
    apply sub_eq_zero.mp
    apply (cancel_epi h).1
    simpa only [comp_zero] using hc.symm

end CochainComplex.HomComplex

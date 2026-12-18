/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.LocalPostFunctorReadoutReflection
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowPolynomialMorphism

/-!
# Actual polynomial reflection with target-local native preservation

The native inverse homology naturality at the target degree intertwines its
actual original operators. Native `mapEnd` and additive integer sums transport
finite polynomials. The local readout comparison then identifies the direct
postcomposed polynomial readout; faithfulness reflects its zero without a
globally exact postfunctor or projective source.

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
  (Ψ : C ⥤ D) [Ψ.Additive] (G : D ⥤ E) [G.Additive] (θ : Ψ ⟶ Ψ)
  (K : CochainComplex C ℤ) (n : ℤ)
  [G.PreservesLeftHomologyOf (((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n)]

private lemma local_operator_intertwining :
    G.map (HomologicalComplex.homologyMap ((θ.mapHomologicalComplex (.up ℤ)).app K) n) ≫
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) =
      (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) ≫
        HomologicalComplex.homologyMap
          (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n := by
  change G.map (HomologicalComplex.homologyMap ((θ.mapHomologicalComplex (.up ℤ)).app K) n) ≫
      (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
        HomologicalComplex.homologyMap
          (𝟙 ((G.mapHomologicalComplex (.up ℤ)).obj ((Ψ.mapHomologicalComplex (.up ℤ)).obj K))) n) =
    (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
      HomologicalComplex.homologyMap
        (𝟙 ((G.mapHomologicalComplex (.up ℤ)).obj ((Ψ.mapHomologicalComplex (.up ℤ)).obj K))) n) ≫
      HomologicalComplex.homologyMap ((G.mapHomologicalComplex (.up ℤ)).map
        ((θ.mapHomologicalComplex (.up ℤ)).app K)) n
  simp only [HomologicalComplex.homologyMap_id, Category.comp_id]
  exact ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor D (.up ℤ) n).map
      ((θ.mapHomologicalComplex (.up ℤ)).app K)) G

private lemma local_operator_power (i : ℕ) :
    G.map (((End.of (HomologicalComplex.homologyMap
        ((θ.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) ≫
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) =
      (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) ≫
        ((End.of (HomologicalComplex.homologyMap
          (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom := by
  have hm := congrArg End.asHom
    ((G.mapEnd (((Ψ.mapHomologicalComplex (.up ℤ)).obj K).homology n)).map_pow
      (End.of (HomologicalComplex.homologyMap ((θ.mapHomologicalComplex (.up ℤ)).app K) n)) i)
  rw [hm]
  exact actual_end_power_intertwining _ _ _ (local_operator_intertwining Ψ G θ K n) i

private lemma local_polynomial_intertwining (A : Finset ℕ) (c : ℕ → ℤ) :
    G.map (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
        ((θ.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) ≫
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) =
      (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) := by
  rw [G.map_sum, sum_comp, comp_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [G.map_zsmul, zsmul_comp, comp_zsmul]
  exact congrArg (fun f => c i • f) (local_operator_power Ψ G θ K n i)

variable (Φ : C ⥤ D) [Φ.Additive] (τ : Φ ⟶ Ψ)

/-- **Target-local native preservation transports the actual finite-polynomial coefficient readout.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$, actual
$\tau$, additive $G$, target endomorphism $\theta$, arbitrary original $P$,
integer $K$, $n\in\mathbb Z$, finite $A$, integer weights $c$ and original $x$.
Assume only native local kernel/boundary-cokernel preservation at $\Psi K$ degree $n$.
With native $h=c_{G,\Psi K}^{-1};H^n(m_{\Psi,G})$, the direct postcomposed
polynomial readout equals $G(r_\tau(x);p(H^n\theta));h$.
Local inverse naturality, native powers and the proved local readout comparison
give this actual formula without global exactness or source projectivity.

Source: derived here. -/
lemma localPostFunctor_polynomial_comparison (P : C) (A : Finset ℕ) (c : ℕ → ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) =
      G.map (coefficientHomologyReadout Φ Ψ τ P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((θ.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom)) ≫
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) := by
  let p := ∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
    ((θ.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom
  let pg := ∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
    (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom
  let h := ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
    HomologicalComplex.homologyMap
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n
  have hr : coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x =
      G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ h := by
    dsimp [h]
    rw [localPostFunctorReadout_comparison, Category.assoc]
  have hp : G.map p ≫ h = h ≫ pg := local_polynomial_intertwining Ψ G θ K n A c
  change coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x ≫ pg =
    G.map (coefficientHomologyReadout Φ Ψ τ P K n x ≫ p) ≫ h
  calc
    coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x ≫ pg =
        (G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ h) ≫ pg :=
      congrArg (fun f => f ≫ pg) hr
    _ = G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ (h ≫ pg) := Category.assoc _ _ _
    _ = G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ (G.map p ≫ h) :=
      congrArg (fun f => G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ f) hp.symm
    _ = (G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫ G.map p) ≫ h :=
      (Category.assoc _ _ _).symm
    _ = G.map (coefficientHomologyReadout Φ Ψ τ P K n x ≫ p) ≫ h := by rw [G.map_comp]

/-- **Faithful target-local preservation reflects the actual finite-polynomial readout zero.**
For abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$, actual
$\tau$, additive faithful $G$, target endomorphism $\theta$, arbitrary $P$,
integer $K$, $n\in\mathbb Z$, finite $A$, integer weights $c$ and original $x$,
assume only the native local kernel/boundary-cokernel preservation at $\Psi K$.
Then the direct postcomposed polynomial readout is zero if and only if the
original polynomial readout is zero. The actual local comparison maps are
invertible, and faithfulness reflects their remaining mapped original morphism.
No global exactness, fullness or source projectivity is assumed.

Source: derived here. -/
lemma localPostFunctor_polynomial_zero_iff [G.Faithful] (P : C)
    (A : Finset ℕ) (c : ℕ → ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          (((Functor.whiskerRight θ G).mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) = 0 ↔
      coefficientHomologyReadout Φ Ψ τ P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((θ.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) = 0 := by
  constructor
  · intro hz
    rw [localPostFunctor_polynomial_comparison] at hz
    letI : IsIso (HomologicalComplex.homologyMap
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) := by
      infer_instance
    have hm : G.map (coefficientHomologyReadout Φ Ψ τ P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((θ.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom)) = 0 := by
      apply (cancel_mono
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n)).1
      simpa only [zero_comp] using hz
    apply G.map_injective
    simpa only [G.map_zero] using hm
  · intro hz
    rw [localPostFunctor_polynomial_comparison, hz, G.map_zero, zero_comp]

end CochainComplex.HomComplex

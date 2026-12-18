/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.LocalPreservedCoefficientReadout
public import MathlibExt.Algebra.Homology.HomComplex.NormalizedSingleClassFunctorComposition

/-!
# Actual postfunctor readouts with preservation only at the target complex

The native coefficient rectangle reads the original map through the target
coefficient comparison. Consequently postcomposition needs local kernel and
boundary-cokernel preservation only for that target complex at the chosen degree.
The selected-data representative proof gives the native homology comparison;
normalized single-class composition then gives the actual readout formula.
Faithfulness reflects its kernel, without a globally exact postfunctor.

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
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ)
  (G : D ⥤ E) [G.Additive]

private lemma localMappedSingleComparison (Q : D) (L : CochainComplex D ℤ) (n : ℤ)
    [G.PreservesLeftHomologyOf (L.sc n)]
    (y : CohomologyClass ((CochainComplex.singleFunctor D 0).obj Q) L n) :
    singleSourceHomologyComparison (G.obj Q) ((G.mapHomologicalComplex (.up ℤ)).obj L) n
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app Q)
          (CohomologyClass.mapFunctorAddHom G y)) ≫ ((L.sc n).mapHomologyIso G).hom =
      G.map (singleSourceHomologyComparison Q L n y) := by
  let h := (L.sc n).leftHomologyData
  have hc := localPreservedCoefficientReadout_comparison G G (𝟙 G) Q L n h y
  change (singleSourceHomologyComparison (G.obj Q) ((G.mapHomologicalComplex (.up ℤ)).obj L) n
      (CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app Q)
        (CohomologyClass.mapFunctorAddHom G y)) ≫
      HomologicalComplex.homologyMap (((𝟙 G).mapHomologicalComplex (.up ℤ)).app L) n) ≫
      (h.map G).homologyIso.hom =
    (𝟙 (G.obj Q)) ≫ G.map (singleSourceHomologyComparison Q L n y ≫ h.homologyIso.hom) at hc
  simp only [NatTrans.mapHomologicalComplex_id, NatTrans.id_app,
    HomologicalComplex.homologyMap_id, Category.comp_id, Category.id_comp] at hc
  have he : ((L.sc n).mapHomologyIso G).hom ≫ G.map h.homologyIso.hom =
      (h.map G).homologyIso.hom := by
    rw [h.mapHomologyIso_eq G]
    change ((h.map G).homologyIso.hom ≫ G.map h.homologyIso.inv) ≫
      G.map h.homologyIso.hom = (h.map G).homologyIso.hom
    rw [Category.assoc, ← G.map_comp, Iso.inv_hom_id, G.map_id, Category.comp_id]
  apply (cancel_mono (G.map h.homologyIso.hom)).1
  rw [Category.assoc, he, ← G.map_comp]
  exact hc

private lemma localMappedSingleComparison_inverse (Q : D) (L : CochainComplex D ℤ) (n : ℤ)
    [G.PreservesLeftHomologyOf (L.sc n)]
    (y : CohomologyClass ((CochainComplex.singleFunctor D 0).obj Q) L n) :
    singleSourceHomologyComparison (G.obj Q) ((G.mapHomologicalComplex (.up ℤ)).obj L) n
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app Q)
          (CohomologyClass.mapFunctorAddHom G y)) =
      G.map (singleSourceHomologyComparison Q L n y) ≫ ((L.sc n).mapHomologyIso G).inv := by
  apply (cancel_mono ((L.sc n).mapHomologyIso G).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact localMappedSingleComparison G Q L n y

variable (P : C) (K : CochainComplex C ℤ) (n : ℤ)
  [G.PreservesLeftHomologyOf (((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n)]

/-- **Target-local native preservation is enough for the actual postfunctor readout comparison.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi:C\to D$,
actual $\tau:\Phi\to\Psi$, additive $G:D\to E$, arbitrary original $P$,
integer $K$, $n\in\mathbb Z$ and original $x$.
Assume only native local preservation of the outgoing kernel and boundary cokernel
of $\Psi K$ at $n$. With the existing native $c_{G,\Psi K}$ and mapped-complex
comparison $m_{\Psi,G}$,
$r_{\tau G}(x)=G(r_\tau(x));c_{G,\Psi K}^{-1};H^n(m_{\Psi,G})$.
The target representative and normalized single-class composition prove this
formula without preservation of $\Phi K$, global exactness or source projectivity.

Source: derived here. -/
lemma localPostFunctorReadout_comparison
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x =
      (G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫
        ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv) ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n := by
  have hg := singleSourceHomologyComparison_mapped_natTrans (Φ ⋙ G) (Ψ ⋙ G) P K n
    (Functor.whiskerRight τ G) x
  change coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x =
    G.map (τ.app P) ≫ singleSourceHomologyComparison ((Ψ ⋙ G).obj P)
      (((Ψ ⋙ G).mapHomologicalComplex (.up ℤ)).obj K) n
      (CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex (Ψ ⋙ G) (.up ℤ) 0).inv.app P)
        (CohomologyClass.mapFunctorAddHom (Ψ ⋙ G) x)) at hg
  rw [← normalizedSingleClass_functor_composition Ψ G P K n x] at hg
  change coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x =
    G.map (τ.app P) ≫ singleSourceHomologyComparison (G.obj (Ψ.obj P))
      ((G.mapHomologicalComplex (.up ℤ)).obj ((Ψ.mapHomologicalComplex (.up ℤ)).obj K)) n
      (CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app (Ψ.obj P))
        (CohomologyClass.mapFunctorAddHom G
          (CohomologyClass.precompAddHom
            ((HomologicalComplex.singleMapHomologicalComplex Ψ (.up ℤ) 0).inv.app P)
            (CohomologyClass.mapFunctorAddHom Ψ x)))) at hg
  have ho := singleSourceHomologyComparison_mapped_natTrans Φ Ψ P K n τ x
  change coefficientHomologyReadout Φ Ψ τ P K n x = τ.app P ≫
    singleSourceHomologyComparison (Ψ.obj P) ((Ψ.mapHomologicalComplex (.up ℤ)).obj K) n
      (CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex Ψ (.up ℤ) 0).inv.app P)
        (CohomologyClass.mapFunctorAddHom Ψ x)) at ho
  change coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x =
    (G.map (coefficientHomologyReadout Φ Ψ τ P K n x) ≫
      ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv) ≫
      HomologicalComplex.homologyMap
        (𝟙 ((G.mapHomologicalComplex (.up ℤ)).obj ((Ψ.mapHomologicalComplex (.up ℤ)).obj K))) n
  rw [HomologicalComplex.homologyMap_id, Category.comp_id, hg,
    localMappedSingleComparison_inverse, ← Category.assoc, ← G.map_comp, ← ho]

/-- **Faithful target-local preservation reflects the actual coefficient readout kernel.**
For abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$, actual
$\tau$, additive faithful $G$, arbitrary $P$, integer $K$ and $n\in\mathbb Z$,
assume only native local preservation at the target $\Psi K$ degree $n$.
Then $r_{\tau G}(x)=0\iff r_\tau(x)=0$. Native local comparison maps cancel,
and faithfulness reflects the remaining mapped original morphism. Fullness,
global exactness and original/mapped projectivity are absent.

Source: derived here. -/
lemma localPostFunctorReadout_zero_iff [G.Faithful]
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x = 0 ↔
      coefficientHomologyReadout Φ Ψ τ P K n x = 0 := by
  constructor
  · intro hz
    rw [localPostFunctorReadout_comparison] at hz
    letI : IsIso (HomologicalComplex.homologyMap
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) := by
      infer_instance
    have hm : G.map (coefficientHomologyReadout Φ Ψ τ P K n x) = 0 := by
      apply (cancel_mono ((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv).1
      apply (cancel_mono (HomologicalComplex.homologyMap
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n)).1
      simpa only [zero_comp] using hz
    apply G.map_injective
    simpa only [G.map_zero] using hm
  · intro hz
    rw [localPostFunctorReadout_comparison, hz, G.map_zero, zero_comp, zero_comp]

/-- **Faithful target-local preservation identifies the actual original readout kernels.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$, actual
$\tau$, additive faithful $G$, arbitrary $P$, integer $K$ and $n\in\mathbb Z$.
Native local kernel/boundary-cokernel preservation only at $\Psi K$ gives equal
native original kernels for $r_\tau$ and $r_{\tau G}$. The actual zero criterion
proves equality, without global exactness or a larger mapped-Hom comparison.

Source: derived here. -/
lemma localPostFunctorReadout_kernel [G.Faithful] :
    (coefficientHomologyReadout Φ Ψ τ P K n).ker =
      (coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n).ker := by
  ext x
  exact (localPostFunctorReadout_zero_iff Φ Ψ τ G P K n x).symm

end CochainComplex.HomComplex

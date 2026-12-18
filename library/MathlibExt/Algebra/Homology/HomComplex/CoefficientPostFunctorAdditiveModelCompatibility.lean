/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutPostFunctorKernels
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutAdditiveQuotientTransport
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutNativeHomotopyModels

/-!
# Actual postfunctor factors retain the published additive source and model maps

The original additive kernel-quotient transport is the published native map.
Postfunctor image factors retain its actual source-complex characteristic, with
no exactness or projectivity of the original coefficient functors or sources.
For an actual native homotopy model, this formula reads the original inverse
quotient operation through the native mapped homology inverse.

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
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **The actual postfunctor image factor retains the published additive source-complex quotient map.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau:\Phi\to\Psi$, additive exact $G$, arbitrary original $P',P$,
$g:P'\to P$, integer complexes $K,L$, $q:K\to L$, $n\in\mathbb Z$ and
native original kernel-quotient class $z$.
The factor after the published additive quotient map has value
$G(\Phi(g));F_G(z);H^n((\Psi;G)q)$.
The actual original quotient generator and additive readout rectangle prove this
equation, without original coefficient exactness or original/mapped projectivity.

Source: derived here. -/
lemma coefficientPostFunctor_additive_source_complex_value {P P' : C}
    (g : P' ⟶ P) {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ)
    (z : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n ⧸
      (coefficientHomologyReadout Φ Ψ τ P K n).ker) :
    (coefficientReadout_postFunctor_range_factor Φ Ψ τ G P' L n
        (coefficientReadout_additive_source_complex_quotient Φ Ψ τ g q n z)).val =
      (G.map (Φ.map g) ≫ (coefficientReadout_postFunctor_range_factor Φ Ψ τ G P K n z).val) ≫
        HomologicalComplex.homologyMap (((Ψ ⋙ G).mapHomologicalComplex (.up ℤ)).map q) n := by
  refine Quotient.inductionOn z ?_
  intro x
  rw [coefficientReadout_additive_source_complex_quotient_mk]
  change coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P' L n
      (CohomologyClass.postcompAddHom q
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g) x)) =
    (G.map (Φ.map g) ≫
      coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x) ≫ _
  exact coefficientHomologyReadout_source_complex_additive (Φ ⋙ G) (Ψ ⋙ G)
    (Functor.whiskerRight τ G) g q n x

/-- **The actual postfunctor image factor reads the native inverse of an original homotopy model.**
For abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau$, additive exact $G$, arbitrary original $P$, integer complexes
$K,L$, actual native $h:K\simeq_h L$, $n\in\mathbb Z$ and original
$L$ kernel-quotient class $z$, the factor after the published original inverse
quotient map has value $F_G(z);H^n((\Psi;G)h)^{-1}$.
The inverse is the existing native homology isomorphism of the actual mapped
homotopy equivalence; no mapped-model isomorphism or original exactness is assumed.

Source: derived here. -/
lemma coefficientPostFunctor_native_model_inverse_value (P : C)
    {K L : CochainComplex C ℤ} (h : _root_.HomotopyEquiv K L) (n : ℤ)
    (z : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) L n ⧸
      (coefficientHomologyReadout Φ Ψ τ P L n).ker) :
    (coefficientReadout_postFunctor_range_factor Φ Ψ τ G P K n
        (coefficientReadout_additive_source_complex_quotient Φ Ψ τ (𝟙 P) h.inv n z)).val =
      (coefficientReadout_postFunctor_range_factor Φ Ψ τ G P L n z).val ≫
        (((Ψ ⋙ G).mapHomotopyEquiv h).toHomologyIso n).inv := by
  change (coefficientReadout_postFunctor_range_factor Φ Ψ τ G P K n
      (coefficientReadout_additive_source_complex_quotient Φ Ψ τ (𝟙 P) h.inv n z)).val =
    (coefficientReadout_postFunctor_range_factor Φ Ψ τ G P L n z).val ≫
      HomologicalComplex.homologyMap (((Ψ ⋙ G).mapHomologicalComplex (.up ℤ)).map h.inv) n
  rw [coefficientPostFunctor_additive_source_complex_value, Φ.map_id, G.map_id, Category.id_comp]

end CochainComplex.HomComplex

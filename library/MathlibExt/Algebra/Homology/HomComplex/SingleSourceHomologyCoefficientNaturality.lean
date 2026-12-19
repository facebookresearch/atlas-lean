/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.SingleSourceHomologyComparison
public import MathlibExt.Algebra.Homology.HomComplex.MappedQuotientNaturality
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyCoefficientHomotopy
public import Mathlib.Algebra.Homology.Additive

/-!
# Additive coefficient naturality of the original single-source homology comparison

The arbitrary-source comparison sends an original Hom-complex class to a morphism
into native homology. Its coefficient diagram uses the native single-complex
comparison, which needs only zero-morphism preservation, and the already earned
mapped-quotient naturality. The images of the source object need no projectivity,
and the coefficient functors need no exactness. All four category worlds are
independent, and the original natural transformation may be noninvertible.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive]
  (P : C) (K : CochainComplex C ℤ) (n : ℤ)

/-- **An arbitrary additive coefficient transformation gives the original homology diagram.**
Fix preadditive $C:\mathrm{Type}\,u_C$ with Hom world $v_C$ and a zero object,
abelian $D:\mathrm{Type}\,u_D$ with Hom world $v_D$, additive $\Phi,\Psi:C\to D$,
$P\in C$, integer complex $K$, $n\in\mathbb Z$, $\tau:\Phi\to\Psi$ and
$x\in H^n\operatorname{Hom}(P[0],K)$. Let $\chi_\Phi$ be the native
$\Phi(P[0])\cong\Phi(P)[0]$ comparison and
$\zeta_\Phi(x)=(\chi_\Phi^{-1})^*(\Phi_*x)$, with the same definitions for $\Psi$.
For the earned arbitrary-source comparison $\sigma$, one has
$\sigma_{\Phi P,\Phi K,n}(\zeta_\Phi x);H^n(\tau_K)
=\tau_P;\sigma_{\Psi P,\Psi K,n}(\zeta_\Psi x)$.
The native single-complex comparison and original quotient maps determine every arrow.

Source: derived here. -/
lemma singleSourceHomologyComparison_mapped_natTrans (τ : Φ ⟶ Ψ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    singleSourceHomologyComparison (Φ.obj P) ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ x)) ≫
        HomologicalComplex.homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app K) n =
      τ.app P ≫
        singleSourceHomologyComparison (Ψ.obj P) ((Ψ.mapHomologicalComplex (.up ℤ)).obj K) n
          (CohomologyClass.precompAddHom
            ((HomologicalComplex.singleMapHomologicalComplex Ψ (.up ℤ) 0).inv.app P)
            (CohomologyClass.mapFunctorAddHom Ψ x)) := by
  let eΦ := HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0
  let eΨ := HomologicalComplex.singleMapHomologicalComplex Ψ (.up ℤ) 0
  have hid : eΦ.inv.app P ≫ eΦ.hom.app P = 𝟙 _ := (eΦ.app P).inv_hom_id
  have hs : eΦ.inv.app P ≫
      (τ.mapHomologicalComplex (.up ℤ)).app ((CochainComplex.singleFunctor C 0).obj P) =
        (CochainComplex.singleFunctor D 0).map (τ.app P) ≫ eΨ.inv.app P := by
    calc
      _ = eΦ.inv.app P ≫
          (eΦ.hom.app P ≫ (CochainComplex.singleFunctor D 0).map (τ.app P) ≫
            eΨ.inv.app P) := by
        rw [HomologicalComplex.natTransMapHomologicalComplex_app_single_obj τ (.up ℤ) 0 P]
      _ = (CochainComplex.singleFunctor D 0).map (τ.app P) ≫ eΨ.inv.app P := by
        rw [← Category.assoc, hid, Category.id_comp]
  have hq : CohomologyClass.postcompAddHom ((τ.mapHomologicalComplex (.up ℤ)).app K)
      (CohomologyClass.precompAddHom (eΦ.inv.app P) (CohomologyClass.mapFunctorAddHom Φ x)) =
      CohomologyClass.precompAddHom ((CochainComplex.singleFunctor D 0).map (τ.app P))
        (CohomologyClass.precompAddHom (eΨ.inv.app P) (CohomologyClass.mapFunctorAddHom Ψ x)) := by
    rw [CohomologyClass.precomp_postcomp_rectangle,
      CohomologyClass.mapFunctorAddHom_natTrans Φ τ x,
      ← CohomologyClass.precompAddHom_comp_coefficient, hs,
      CohomologyClass.precompAddHom_comp_coefficient]
  have he := congrArg
    (singleSourceHomologyComparison (Φ.obj P) ((Ψ.mapHomologicalComplex (.up ℤ)).obj K) n) hq
  simpa only [singleSourceHomologyComparison_complex_naturality,
    singleSourceHomologyComparison_source_naturality] using he

end CochainComplex.HomComplex

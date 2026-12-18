/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.SingleSourceHomologyCoefficientNaturality
public import MathlibExt.Algebra.Homology.HomComplex.SingleSourceHomologyTargetShift
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Original coefficient diagrams after native target-shift transport

The native mapped-complex shift comparisons have identity degree components.
Every original additive coefficient transformation therefore gives a commuting
square between these comparisons. Native homology-shift naturality then transports
the already earned arbitrary-source coefficient diagram to every shifted integer
degree. The actual quotient right shift and original source coefficient are retained.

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
  (K : CochainComplex C ℤ) (a n : ℤ)

local notation "cΦ" => ((Φ.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app K
local notation "cΨ" => ((Ψ.mapHomologicalComplex (.up ℤ)).commShiftIso a).hom.app K
local notation "sΦ" =>
  ((HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftIso a n (n + a)
    (by omega)).hom.app ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
local notation "sΨ" =>
  ((HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftIso a n (n + a)
    (by omega)).hom.app ((Ψ.mapHomologicalComplex (.up ℤ)).obj K)

private lemma mappedShift_coefficient_square (τ : Φ ⟶ Ψ) :
    (τ.mapHomologicalComplex (.up ℤ)).app (K⟦a⟧) ≫ cΨ =
      cΦ ≫ ((τ.mapHomologicalComplex (.up ℤ)).app K)⟦a⟧' := by
  apply HomologicalComplex.hom_ext
  intro i
  simp only [HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
    Category.comp_id, Category.id_comp]
  rfl

/-- **The actual homology target-shift comparisons commute with every additive coefficient.**
Fix preadditive $C:\mathrm{Type}\,u_C$ with Hom world $v_C$ and zero object,
abelian $D:\mathrm{Type}\,u_D$ with Hom world $v_D$, additive $\Phi,\Psi:C\to D$,
integer complex $K$, $a,n\in\mathbb Z$ and $\tau:\Phi\to\Psi$.
Write $c_\Phi:\Phi(K[a])\cong(\Phi K)[a]$ for native shift commutation and
$s_\Phi:H^n((\Phi K)[a])\cong H^{n+a}(\Phi K)$ for native homology shift,
with the same data for $\Psi$. Then
$H^n(\tau_{K[a]});H^n(c_\Psi);s_\Psi
=H^n(c_\Phi);s_\Phi;H^{n+a}(\tau_K)$.
The identity degree components and native homology-shift naturality earn the square.

Source: derived here. -/
lemma homologyShift_mapped_coefficient_naturality (τ : Φ ⟶ Ψ) :
    HomologicalComplex.homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app (K⟦a⟧)) n ≫
        HomologicalComplex.homologyMap cΨ n ≫ sΨ =
      HomologicalComplex.homologyMap cΦ n ≫ sΦ ≫
        HomologicalComplex.homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app K) (n + a) := by
  have hs := ((HomologicalComplex.homologyFunctor D (.up ℤ) 0).shiftIso a n (n + a)
    (by omega)).hom.naturality ((τ.mapHomologicalComplex (.up ℤ)).app K)
  change HomologicalComplex.homologyMap
      (((τ.mapHomologicalComplex (.up ℤ)).app K)⟦a⟧') n ≫ sΨ =
      sΦ ≫ HomologicalComplex.homologyMap
        ((τ.mapHomologicalComplex (.up ℤ)).app K) (n + a) at hs
  calc
    _ = HomologicalComplex.homologyMap
        ((τ.mapHomologicalComplex (.up ℤ)).app (K⟦a⟧) ≫ cΨ) n ≫ sΨ := by
      rw [HomologicalComplex.homologyMap_comp, Category.assoc]
    _ = HomologicalComplex.homologyMap
        (cΦ ≫ ((τ.mapHomologicalComplex (.up ℤ)).app K)⟦a⟧') n ≫ sΨ := by
      rw [mappedShift_coefficient_square]
    _ = HomologicalComplex.homologyMap cΦ n ≫
        HomologicalComplex.homologyMap
          (((τ.mapHomologicalComplex (.up ℤ)).app K)⟦a⟧') n ≫ sΨ := by
      rw [HomologicalComplex.homologyMap_comp, Category.assoc]
    _ = _ := by rw [hs]

/-- **The original shifted class gives the coefficient diagram in the native unshifted
homology degree.**
Fix preadditive $C$ with zero object and independent $u_C,v_C$, abelian $D$ with
independent $u_D,v_D$, additive $\Phi,\Psi:C\to D$, $P\in C$, integer complex $K$,
$a,n\in\mathbb Z$, $\tau:\Phi\to\Psi$ and
$x\in H^{n+a}\operatorname{Hom}(P[0],K)$. Let $S_a x$ be the actual signed-boundary
quotient shift and $\zeta_\Phi$ the native mapped single-source quotient comparison.
Transport $\sigma_{\Phi P,\Phi(K[a]),n}(\zeta_\Phi(S_a x))$ by $H^n(c_\Phi);s_\Phi$,
with the same definitions for $\Psi$. The resulting morphisms into degree $n+a$
satisfy the original coefficient equation with $\tau_P$ and $H^{n+a}(\tau_K)$.
No exactness or projective-image assumption is used.

Source: derived here. -/
lemma singleSourceHomologyComparison_shifted_mapped_natTrans (P : C) (τ : Φ ⟶ Ψ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K (n + a)) :
    singleSourceHomologyComparison (Φ.obj P) ((Φ.mapHomologicalComplex (.up ℤ)).obj (K⟦a⟧)) n
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ (CohomologyClass.rightShiftAddHom a n rfl x))) ≫
        HomologicalComplex.homologyMap cΦ n ≫ sΦ ≫
        HomologicalComplex.homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app K) (n + a) =
      τ.app P ≫
        singleSourceHomologyComparison (Ψ.obj P) ((Ψ.mapHomologicalComplex (.up ℤ)).obj (K⟦a⟧)) n
          (CohomologyClass.precompAddHom
            ((HomologicalComplex.singleMapHomologicalComplex Ψ (.up ℤ) 0).inv.app P)
            (CohomologyClass.mapFunctorAddHom Ψ (CohomologyClass.rightShiftAddHom a n rfl x))) ≫
          HomologicalComplex.homologyMap cΨ n ≫ sΨ := by
  have h := singleSourceHomologyComparison_mapped_natTrans Φ Ψ P (K⟦a⟧) n τ
    (CohomologyClass.rightShiftAddHom a n rfl x)
  have he := congrArg (fun f => f ≫ HomologicalComplex.homologyMap cΨ n ≫ sΨ) h
  have hc := homologyShift_mapped_coefficient_naturality Φ Ψ K a n τ
  simpa only [Category.assoc, hc] using he

/-- **Native target-shift transport retains an actual original unshifted quotient representative.**
For preadditive $C$ with zero object and independent worlds, abelian $D$ with
independent worlds, additive $\Phi:C\to D$, $P\in C$, integer complex $K$,
$a,n\in\mathbb Z$ and $x\in H^{n+a}\operatorname{Hom}(P[0],K)$,
let $y=\zeta_\Phi(S_a x)$. Then
$\sigma_{\Phi P,\Phi(K[a]),n}(y);H^n(c_\Phi);s_\Phi
=\sigma_{\Phi P,\Phi K,n+a}(U_a((c_\Phi)_*y))$.
Here $S_a,U_a$ are the actual signed quotient shifts and all comparisons are native.

Source: derived here. -/
lemma singleSourceHomologyComparison_shifted_mapped_representative (P : C)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K (n + a)) :
    singleSourceHomologyComparison (Φ.obj P) ((Φ.mapHomologicalComplex (.up ℤ)).obj (K⟦a⟧)) n
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ (CohomologyClass.rightShiftAddHom a n rfl x))) ≫
        HomologicalComplex.homologyMap cΦ n ≫ sΦ =
      singleSourceHomologyComparison (Φ.obj P) ((Φ.mapHomologicalComplex (.up ℤ)).obj K) (n + a)
        (CohomologyClass.rightUnshiftAddHom rfl
          (CohomologyClass.postcompAddHom cΦ
            (CohomologyClass.precompAddHom
              ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
              (CohomologyClass.mapFunctorAddHom Φ
                (CohomologyClass.rightShiftAddHom a n rfl x))))) := by
  rw [← singleSourceHomologyComparison_complex_naturality,
    singleSourceHomologyComparison_rightUnshift]

end CochainComplex.HomComplex

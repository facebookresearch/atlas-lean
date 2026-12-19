/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.MappedSingleCocycleNormalization
public import MathlibExt.Algebra.Homology.HomComplex.SingleSourceHomologyComparison
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Exact faithful coefficients reflect projective-source classes without fullness

The native homology comparison of an exact additive coefficient functor retains
its original cycle projection. Thus the arbitrary-source cohomology readout of
a mapped class is the actual mapped original readout. Faithfulness reflects zero
of that morphism. For a projective source, the existing canonical reader reflects
zero of the original class, giving quotient injectivity without fullness of the
coefficient functor or projectivity of its image of the source.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]

local instance exactCoefficientPreservesHomology : Φ.PreservesHomology := by
  letI : Φ.PreservesEpimorphisms := by infer_instance
  letI : ∀ {U V : C} (f : U ⟶ V), PreservesLimit (parallelPair f 0) Φ :=
    fun {U} {V} f => by infer_instance
  exact Functor.preservesHomology_of_preservesEpis_and_kernels Φ

/-- **The native homology comparison of an exact coefficient retains the original projection.**
Fix abelian $C:\mathrm{Type}\,u_C$ with Hom world $v_C$, abelian
$D:\mathrm{Type}\,u_D$ with Hom world $v_D$, additive $\Phi:C\to D$ preserving
finite limits and colimits, and original short complex $S$ in $C$.
For native $c:H(S\Phi)\cong\Phi(H(S))$ and $e:Z(S\Phi)\cong\Phi(Z(S))$,
$\pi_{S\Phi};c=e;\Phi(\pi_S)$.
The existing native homology and cycle comparison isomorphisms determine the equation.

Source: derived here. -/
lemma exactCoefficient_homology_projection (S : ShortComplex C) :
    (S.map Φ).homologyπ ≫ (S.mapHomologyIso Φ).hom =
      (S.mapCyclesIso Φ).hom ≫ Φ.map S.homologyπ := by
  let h := S.homologyData.left
  rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq (F := Φ) (hl := h),
    ShortComplex.LeftHomologyData.mapCyclesIso_eq (F := Φ) (hl := h)]
  change (S.map Φ).homologyπ ≫ (h.map Φ).homologyIso.hom ≫ Φ.map h.homologyIso.inv =
    ((h.map Φ).cyclesIso.hom ≫ Φ.map h.cyclesIso.inv) ≫ Φ.map S.homologyπ
  calc
    _ = ((S.map Φ).homologyπ ≫ (h.map Φ).homologyIso.hom) ≫ Φ.map h.homologyIso.inv := by
      rw [Category.assoc]
    _ = ((h.map Φ).cyclesIso.hom ≫ Φ.map h.π) ≫ Φ.map h.homologyIso.inv := by
      rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
    _ = (h.map Φ).cyclesIso.hom ≫ Φ.map (h.π ≫ h.homologyIso.inv) := by
      rw [Category.assoc, ← Φ.map_comp]
    _ = _ := by
      rw [ShortComplex.LeftHomologyData.π_comp_homologyIso_inv, Φ.map_comp, ← Category.assoc]

/-- **The exact coefficient maps the actual arbitrary-source homology readout.**
For abelian $C,D$ with independent object/Hom worlds, additive $\Phi:C\to D$
preserving finite limits and colimits, arbitrary $P\in C$, integer complex $K$,
$n\in\mathbb Z$ and $x\in H^n\operatorname{Hom}(P[0],K)$, let
$\zeta_\Phi x=(\chi_\Phi^{-1})^*(\Phi_*x)$ use the native single-source comparison.
Then $\sigma_{\Phi P,\Phi K,n}(\zeta_\Phi x);c_{K,n}
=\Phi(\sigma_{P,K,n}x)$, where $c_{K,n}:H^n(\Phi K)\cong\Phi(H^nK)$ is native.
No projectivity of $P$ or $\Phi P$ is required for this readout equation.

Source: derived here. -/
lemma singleSourceHomologyComparison_exactCoefficient (P : C) (K : CochainComplex C ℤ)
    (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    singleSourceHomologyComparison (Φ.obj P) ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ x)) ≫ ((K.sc n).mapHomologyIso Φ).hom =
      Φ.map (singleSourceHomologyComparison P K n x) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  rw [mappedSingleClass_native_representative,
    singleSourceHomologyComparison_fromSingle, singleSourceHomologyComparison_fromSingle]
  have hk : (ComplexShape.up ℤ).next n = n + 1 :=
    (ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl)
  have hcycle : ((Φ.mapHomologicalComplex (.up ℤ)).obj K).liftCycles (Φ.map f) (n + 1) hk
      (by change Φ.map f ≫ Φ.map (K.d n (n + 1)) = 0
          rw [← Φ.map_comp, hf, Φ.map_zero]) ≫ ((K.sc n).mapCyclesIso Φ).hom =
      Φ.map (K.liftCycles f (n + 1) hk hf) := by
    apply (cancel_mono (Φ.map (K.iCycles n))).1
    rw [Category.assoc, ShortComplex.mapCyclesIso_hom_iCycles,
      HomologicalComplex.liftCycles_i, ← Φ.map_comp, HomologicalComplex.liftCycles_i]
  rw [Category.assoc, exactCoefficient_homology_projection,
    ← Category.assoc, hcycle, ← Φ.map_comp]

/-- **Exact faithful coefficients reflect zero of an original projective-source class.**
Fix abelian $C,D$ with independent worlds, additive faithful $\Phi:C\to D$
preserving finite limits and colimits, projective $P\in C$, integer complex $K$,
$n\in\mathbb Z$ and original $x\in H^n\operatorname{Hom}(P[0],K)$.
The normalized mapped class $\zeta_\Phi x$ is zero if and only if $x=0$.
Faithfulness and the native exact-coefficient projection equation are sufficient;
fullness of $\Phi$ and projectivity of $\Phi(P)$ are not assumed.

Source: derived here. -/
lemma projectiveClass_exactFaithful_eq_zero [Φ.Faithful] (P : C) [Projective P]
    (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
        (CohomologyClass.mapFunctorAddHom Φ x) = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs := congrArg (fun y =>
      singleSourceHomologyComparison (Φ.obj P) ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n y ≫
        ((K.sc n).mapHomologyIso Φ).hom) h
    rw [singleSourceHomologyComparison_exactCoefficient, map_zero, zero_comp] at hs
    have hx : singleSourceHomologyComparison P K n x = 0 :=
      Φ.map_injective (by simpa only [Φ.map_zero] using hs)
    rw [singleSourceHomologyComparison_eq_projectiveReader] at hx
    apply (projectiveHomologyReader P K n).injective
    simpa only [map_zero] using hx
  · intro h
    simp only [h, map_zero]

/-- **The same exact faithful coefficient gives injective projective-source quotient maps.**
For abelian $C,D$ with independent worlds, additive faithful $\Phi:C\to D$
preserving finite limits and colimits, projective $P$, integer complex $K$ and
$n\in\mathbb Z$, the native normalized class map
$\zeta_\Phi:H^n\operatorname{Hom}(P[0],K)\to H^n\operatorname{Hom}(\Phi(P)[0],\Phi K)$
is injective. Zero reflection of the original difference proves injectivity without
fullness or a projective-image hypothesis.

Source: derived here. -/
lemma projectiveClass_exactFaithful_injective [Φ.Faithful] (P : C) [Projective P]
    (K : CochainComplex C ℤ) (n : ℤ) :
    Function.Injective (fun x :
      CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n =>
        CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ x)) := by
  intro x y h
  have hz : CohomologyClass.precompAddHom
      ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
      (CohomologyClass.mapFunctorAddHom Φ (x - y)) = 0 := by
    simp only [map_sub, h, sub_self]
  exact sub_eq_zero.mp ((projectiveClass_exactFaithful_eq_zero Φ P K n (x - y)).1 hz)

end CochainComplex.HomComplex

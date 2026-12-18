/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutSourceComplexRanges
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Original source-complex maps on native coefficient kernel quotients

The actual source-complex class map preserves the readout kernel. Native quotient
descent therefore gives a map between the original kernel quotients, retaining the
same original class characteristic. Its compared readout factor and actual range
factor agree with the source-complex readout map. These are native quotient maps,
without a new comparison isomorphism factory or an expected original lift.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive]
  [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
  (τ : Φ ⟶ Ψ) {P P' : C} [Projective P] [Projective P']
  {K L : CochainComplex C ℤ} (g : P' ⟶ P) (q : K ⟶ L) (n : ℤ)

/-- **The original source-complex class map descends through the actual coefficient kernels.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native $\tau$, original projective $P',P$, $g:P'\to P$, integer complexes
$K,L$, $q:K\to L$ and $n\in\mathbb Z$. The native quotient map sends
$[x]\in H^n\operatorname{Hom}(P[0],K)/\ker r_{P,K}$ to
$[q_*g^*x]\in H^n\operatorname{Hom}(P'[0],L)/\ker r_{P',L}$.
Actual source-complex kernel preservation earns descent without mapped projectivity.

Source: derived here. -/
def coefficientReadout_source_complex_quotient :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n ⧸
      (coefficientHomologyReadout Φ Ψ τ P K n).ker →+
        CohomologyClass ((CochainComplex.singleFunctor C 0).obj P') L n ⧸
          (coefficientHomologyReadout Φ Ψ τ P' L n).ker :=
  QuotientAddGroup.lift (coefficientHomologyReadout Φ Ψ τ P K n).ker
    ((QuotientAddGroup.mk' (coefficientHomologyReadout Φ Ψ τ P' L n).ker).comp
      ((CohomologyClass.postcompAddHom q).comp
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g)))) (by
      intro x hx
      apply (QuotientAddGroup.eq_zero_iff _).2
      exact coefficientReadout_source_complex_kernel Φ Ψ τ g q n x hx)

/-- **The native source-complex quotient map retains the actual original generator.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native $\tau$, original projective sources and original maps $g,q$,
$n\in\mathbb Z$ and original $x$, the preceding quotient map sends $[x]$
to $[q_*g^*x]$. This is the literal native quotient-lift characteristic.

Source: derived here. -/
lemma coefficientReadout_source_complex_quotient_mk
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientReadout_source_complex_quotient Φ Ψ τ g q n (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (CohomologyClass.postcompAddHom q
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g) x)) := rfl

/-- **The native target kernel lift reads the original source-complex quotient characteristic.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native $\tau$, original projective $P',P$, maps $g:P'\to P$, $q:K\to L$,
$n\in\mathbb Z$ and original class $x$. The native kernel lift of the target
readout, applied after the quotient map, equals
$(\Phi(g);r_{P,K}(x));H^n(\Psi q)$.
The native quotient characteristic and actual readout rectangle prove the equation.

Source: derived here. -/
lemma coefficientReadout_source_complex_quotient_readout_mk
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    QuotientAddGroup.kerLift (coefficientHomologyReadout Φ Ψ τ P' L n)
        (coefficientReadout_source_complex_quotient Φ Ψ τ g q n (QuotientAddGroup.mk x)) =
      (Φ.map g ≫ coefficientHomologyReadout Φ Ψ τ P K n x) ≫
        HomologicalComplex.homologyMap ((Ψ.mapHomologicalComplex (.up ℤ)).map q) n := by
  rw [coefficientReadout_source_complex_quotient_mk, QuotientAddGroup.kerLift_mk]
  exact coefficientReadout_source_complex_rectangle Φ Ψ τ g q n x

/-- **The native target range factor retains the actual source-complex image generator.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
native $\tau$, original projective sources and maps $g,q$, $n\in\mathbb Z$
and original class $x$, applying the target native range-kernel lift after the
quotient map equals the actual range map applied to $r_{P,K}^{\mathrm{range}}(x)$.
The statement compares native quotient and actual range maps without a new isomorphism.

Source: derived here. -/
lemma coefficientReadout_source_complex_quotient_range_mk
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    QuotientAddGroup.rangeKerLift (coefficientHomologyReadout Φ Ψ τ P' L n)
        (coefficientReadout_source_complex_quotient Φ Ψ τ g q n (QuotientAddGroup.mk x)) =
      coefficientReadout_source_complex_range Φ Ψ τ g q n
        ((coefficientHomologyReadout Φ Ψ τ P K n).rangeRestrict x) := by
  rw [coefficientReadout_source_complex_quotient_mk]
  change (coefficientHomologyReadout Φ Ψ τ P' L n).rangeRestrict
      (CohomologyClass.postcompAddHom q
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map g) x)) = _
  exact (coefficientReadout_source_complex_range_original Φ Ψ τ g q n x).symm

end CochainComplex.HomComplex

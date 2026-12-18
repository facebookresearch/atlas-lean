/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.ExactFaithfulProjectiveClassReflection
public import MathlibExt.Algebra.Homology.HomComplex.SingleSourceHomologyCoefficientNaturality
public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveHomologyReaderNaturality

/-!
# Original classes read through arbitrary coefficient transformations

For additive functors and an arbitrary natural transformation, the actual mapped
single-source class has a homology readout followed by the transformation's homology
map. If the target coefficient functor is exact, the native homology comparison
identifies this with its original source component followed by the mapped original
readout. A faithful target and an epimorphic source component reflect original
projective-source classes. The first coefficient need not be exact, and neither
mapped source is required to be projective.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ)

/-- **The coefficient homology readout uses the actual transformation on mapped complexes.**
Fix abelian $C,D$ with independent object and Hom worlds, additive $\Phi,\Psi:C\to D$,
$\tau:\Phi\to\Psi$, arbitrary $P\in C$, integer complex $K$ and $n\in\mathbb Z$.
Write $\zeta_\Phi=(\chi_\Phi^{-1})^*\Phi_*$ for the native normalized class map.
The additive readout is $r_{\tau,P,K,n}(x)=\sigma_{\Phi P,\Phi K,n}(\zeta_\Phi x)
;H^n(\tau_K):\Phi P\to H^n(\Psi K)$. It retains the original single comparison
and ordinary homology map, with no exactness or projectivity assumptions.

Source: derived here. -/
def coefficientHomologyReadout (P : C) (K : CochainComplex C ℤ) (n : ℤ) :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n →+
      (Φ.obj P ⟶ ((Ψ.mapHomologicalComplex (.up ℤ)).obj K).homology n) where
  toFun x :=
    singleSourceHomologyComparison (Φ.obj P) ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n
      (CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
        (CohomologyClass.mapFunctorAddHom Φ x)) ≫
      HomologicalComplex.homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app K) n
  map_zero' := by simp only [map_zero, zero_comp]
  map_add' x y := by simp only [map_add, add_comp]

section ExactTarget

variable [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]

local instance : Ψ.PreservesHomology := exactCoefficientPreservesHomology Ψ

/-- **An exact target identifies the actual readout with source-component compression.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi:C\to D$,
$\tau:\Phi\to\Psi$, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$ and
$x\in H^n\operatorname{Hom}(P[0],K)$, assume only $\Psi$ preserves finite limits
and colimits. With native $c_{\Psi,K,n}:H^n(\Psi K)\cong\Psi(H^nK)$,
$r_{\tau,P,K,n}(x);c_{\Psi,K,n}=\tau_P;\Psi(\sigma_{P,K,n}(x))$.
The native coefficient rectangle and original projection prove the equality.

Source: derived here. -/
lemma coefficientHomologyReadout_comparison (P : C) (K : CochainComplex C ℤ)
    (n : ℤ) (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫ ((K.sc n).mapHomologyIso Ψ).hom =
      τ.app P ≫ Ψ.map (singleSourceHomologyComparison P K n x) := by
  change
    (singleSourceHomologyComparison (Φ.obj P)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n
      (CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
        (CohomologyClass.mapFunctorAddHom Φ x)) ≫
      HomologicalComplex.homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app K) n) ≫
      ((K.sc n).mapHomologyIso Ψ).hom = _
  rw [singleSourceHomologyComparison_mapped_natTrans Φ Ψ P K n τ x,
    Category.assoc, singleSourceHomologyComparison_exactCoefficient Ψ P K n x]

/-- **The readout kernel is the kernel of the actual compressed original morphism.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, arbitrary
$\tau:\Phi\to\Psi$, $P$, integer complex $K$, $n\in\mathbb Z$ and original class
$x$. If $\Psi$ preserves finite limits and colimits, then
$r_{\tau,P,K,n}(x)=0\iff\tau_P;\Psi(\sigma_{P,K,n}(x))=0$.
Cancellation uses the native comparison isomorphism, not a supplied output square.

Source: derived here. -/
lemma coefficientHomologyReadout_eq_zero_iff (P : C) (K : CochainComplex C ℤ)
    (n : ℤ) (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x = 0 ↔
      τ.app P ≫ Ψ.map (singleSourceHomologyComparison P K n x) = 0 := by
  constructor
  · intro h
    rw [← coefficientHomologyReadout_comparison Φ Ψ τ P K n x, h, zero_comp]
  · intro h
    apply (cancel_mono ((K.sc n).mapHomologyIso Ψ).hom).1
    rw [coefficientHomologyReadout_comparison, h, zero_comp]

/-- **A faithful exact target and an epimorphic source component reflect the original class.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi:C\to D$,
$\tau:\Phi\to\Psi$, projective $P$, integer complex $K$ and $n\in\mathbb Z$,
assume $\Psi$ is faithful and preserves finite limits and colimits, and $\tau_P$
is epic. Then $r_{\tau,P,K,n}(x)=0\iff x=0$. Exactness of $\Phi$, fullness of
either functor, and projectivity of their images of $P$ are not assumed.

Source: derived here. -/
lemma coefficientHomologyReadout_reflects_zero [Ψ.Faithful] (P : C) [Projective P]
    [Epi (τ.app P)] (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hc := (coefficientHomologyReadout_eq_zero_iff Φ Ψ τ P K n x).1 h
    have hΨ : Ψ.map (singleSourceHomologyComparison P K n x) = 0 :=
      (cancel_epi (τ.app P)).1 (by simpa only [comp_zero] using hc)
    have hx : singleSourceHomologyComparison P K n x = 0 :=
      Ψ.map_injective (by simpa only [Ψ.map_zero] using hΨ)
    rw [singleSourceHomologyComparison_eq_projectiveReader] at hx
    apply (projectiveHomologyReader P K n).injective
    simpa only [map_zero] using hx
  · intro h
    simp only [h, map_zero]

/-- **The same readout is injective on the original projective-source quotient.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, natural
$\tau:\Phi\to\Psi$, projective $P$, integer complex $K$ and $n\in\mathbb Z$.
If $\Psi$ is exact and faithful and $\tau_P$ is epic, then the actual additive
map $r_{\tau,P,K,n}$ is injective. Reflection of zero of the original difference
proves the statement without identifying any larger mapped cohomology group.

Source: derived here. -/
lemma coefficientHomologyReadout_injective [Ψ.Faithful] (P : C) [Projective P]
    [Epi (τ.app P)] (K : CochainComplex C ℤ) (n : ℤ) :
    Function.Injective (coefficientHomologyReadout Φ Ψ τ P K n) := by
  intro x y h
  have hz : coefficientHomologyReadout Φ Ψ τ P K n (x - y) = 0 := by
    rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp
    ((coefficientHomologyReadout_reflects_zero Φ Ψ τ P K n (x - y)).1 hz)

/-- **Original source maps are natural for the compressed coefficient readout.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
natural $\tau:\Phi\to\Psi$, projective $P',P$, $b:P'\to P$, integer complex
$K$, $n\in\mathbb Z$ and original class $x$, one has
$r_{\tau,P',K,n}(b^*x)=\Phi(b);r_{\tau,P,K,n}(x)$.
The original projective reader and the literal naturality equation of $\tau$
determine the source square; neither mapped source is required to be projective.

Source: derived here. -/
lemma coefficientHomologyReadout_source_naturality (P P' : C)
    [Projective P] [Projective P'] (b : P' ⟶ P)
    (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P' K n
        (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map b) x) =
      Φ.map b ≫ coefficientHomologyReadout Φ Ψ τ P K n x := by
  have hs : singleSourceHomologyComparison P' K n
      (CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map b) x) =
      b ≫ singleSourceHomologyComparison P K n x := by
    rw [singleSourceHomologyComparison_eq_projectiveReader P' K n,
      singleSourceHomologyComparison_eq_projectiveReader P K n]
    exact projectiveHomologyReader_source_naturality b x
  apply (cancel_mono ((K.sc n).mapHomologyIso Ψ).hom).1
  calc
    _ = τ.app P' ≫ Ψ.map (b ≫ singleSourceHomologyComparison P K n x) := by
      rw [coefficientHomologyReadout_comparison, hs]
    _ = (τ.app P' ≫ Ψ.map b) ≫ Ψ.map (singleSourceHomologyComparison P K n x) := by
      rw [Ψ.map_comp, Category.assoc]
    _ = (Φ.map b ≫ τ.app P) ≫ Ψ.map (singleSourceHomologyComparison P K n x) := by
      rw [τ.naturality b]
    _ = Φ.map b ≫ (coefficientHomologyReadout Φ Ψ τ P K n x ≫
        ((K.sc n).mapHomologyIso Ψ).hom) := by
      rw [coefficientHomologyReadout_comparison, Category.assoc]
    _ = _ := by rw [Category.assoc]

/-- **Original complex maps are natural for the actual coefficient readout.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, exact $\Psi$,
natural $\tau:\Phi\to\Psi$, projective $P$, integer complexes $K,L$,
$a:K\to L$, $n\in\mathbb Z$ and original class $x$. The equality
$r_{\tau,P,K,n}(x);H^n(\Psi a)=r_{\tau,P,L,n}(a_*x)$ uses the native
homology comparison and the original complex morphism $a$.

Source: derived here. -/
lemma coefficientHomologyReadout_complex_naturality (P : C) [Projective P]
    {K L : CochainComplex C ℤ} (a : K ⟶ L) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        HomologicalComplex.homologyMap ((Ψ.mapHomologicalComplex (.up ℤ)).map a) n =
      coefficientHomologyReadout Φ Ψ τ P L n (CohomologyClass.postcompAddHom a x) := by
  have hh : HomologicalComplex.homologyMap
      ((Ψ.mapHomologicalComplex (.up ℤ)).map a) n ≫ ((L.sc n).mapHomologyIso Ψ).hom =
      ((K.sc n).mapHomologyIso Ψ).hom ≫ Ψ.map (HomologicalComplex.homologyMap a n) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map a) Ψ
  have hs : singleSourceHomologyComparison P L n (CohomologyClass.postcompAddHom a x) =
      singleSourceHomologyComparison P K n x ≫ HomologicalComplex.homologyMap a n := by
    rw [singleSourceHomologyComparison_eq_projectiveReader P L n,
      singleSourceHomologyComparison_eq_projectiveReader P K n]
    exact projectiveHomologyReader_complex_naturality a x
  apply (cancel_mono ((L.sc n).mapHomologyIso Ψ).hom).1
  calc
    _ = coefficientHomologyReadout Φ Ψ τ P K n x ≫
        (HomologicalComplex.homologyMap ((Ψ.mapHomologicalComplex (.up ℤ)).map a) n ≫
          ((L.sc n).mapHomologyIso Ψ).hom) := by rw [Category.assoc]
    _ = coefficientHomologyReadout Φ Ψ τ P K n x ≫
        (((K.sc n).mapHomologyIso Ψ).hom ≫ Ψ.map (HomologicalComplex.homologyMap a n)) := by
      rw [hh]
    _ = (τ.app P ≫ Ψ.map (singleSourceHomologyComparison P K n x)) ≫
        Ψ.map (HomologicalComplex.homologyMap a n) := by
      rw [← Category.assoc, coefficientHomologyReadout_comparison]
    _ = τ.app P ≫ Ψ.map (singleSourceHomologyComparison P K n x ≫
        HomologicalComplex.homologyMap a n) := by rw [Category.assoc, Ψ.map_comp]
    _ = τ.app P ≫ Ψ.map
        (singleSourceHomologyComparison P L n (CohomologyClass.postcompAddHom a x)) := by
      rw [hs]
    _ = _ := (coefficientHomologyReadout_comparison Φ Ψ τ P L n
      (CohomologyClass.postcompAddHom a x)).symm

end ExactTarget

end CochainComplex.HomComplex

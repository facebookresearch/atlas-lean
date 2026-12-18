/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutPostFunctorPolynomials
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowPolynomialQuotientKernels
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Native coefficient-arrow polynomial kernels under an exact faithful postfunctor

Right whiskering gives the native coefficient functor, native `mapArrow` maps
the actual coefficient-arrow object, and native `mapEnd` transports its specified
endomorphism. The polynomial readout comparison therefore retains the same native
arrow data. Faithfulness reflects the actual polynomial kernel, and native
quotient descent gives the specified image factor without a new arrow or End factory.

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
  (P : C) (K : CochainComplex C ℤ) (n : ℤ) (a : End (Arrow.mk τ))
  (A : Finset ℕ) (c : ℕ → ℤ)

local instance : G.PreservesHomology := exactCoefficientPreservesHomology G

/-- **The native mapped coefficient-arrow polynomial readout retains the actual postfunctor formula.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau:\Phi\to\Psi$, additive exact $G$, arbitrary original $P$,
integer $K$, $n\in\mathbb Z$, native $a\in\operatorname{End}(\operatorname{Arrow.mk}\tau)$,
finite $A$ and integer weights $c$. Let $a_G$ be the actual native `mapEnd`
of `mapArrow` of right whiskering by $G$. Its direct polynomial readout equals
$G(r_\tau(x);p(H^n(a_R)));c_{G,\Psi K}^{-1};H^n(m_{\Psi,G})$.
The existing polynomial comparison and native right-component definition prove
this formula without another arrow/endomorphism factory or original coefficient exactness.

Source: derived here. -/
lemma coefficientArrowPolynomialReadout_postFunctor
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientArrowPolynomialReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n
        ((((Functor.whiskeringRight C D E).obj G).mapArrow.mapEnd (Arrow.mk τ)) a) A c x =
      G.map (coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c x) ≫
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) := by
  change coefficientHomologyReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n x ≫
      (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
        (((Functor.whiskerRight a.asHom.right G).mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) =
    G.map (coefficientHomologyReadout Φ Ψ τ P K n x ≫
      (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
        ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom)) ≫ _
  exact coefficientHomologyReadout_postFunctor_polynomial Ψ G a.asHom.right K n Φ τ P A c x

/-- **An exact faithful postfunctor reflects the actual native coefficient-arrow polynomial zero.**
For abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau$, additive exact faithful $G$, arbitrary $P$, integer $K$,
$n\in\mathbb Z$, actual native $a$, finite $A$, integer weights $c$ and
original $x$, the direct native $a_G$ polynomial readout is zero if and only if
the original $a$ polynomial readout is zero. The comparison maps are native
isomorphisms, and faithfulness reflects the remaining actual original morphism.

Source: derived here. -/
lemma coefficientArrowPolynomialReadout_postFunctor_zero_iff [G.Faithful]
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientArrowPolynomialReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n
        ((((Functor.whiskeringRight C D E).obj G).mapArrow.mapEnd (Arrow.mk τ)) a) A c x = 0 ↔
      coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c x = 0 := by
  constructor
  · intro h
    rw [coefficientArrowPolynomialReadout_postFunctor] at h
    letI : IsIso (HomologicalComplex.homologyMap
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n) := by
      infer_instance
    have hg : G.map (coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c x) = 0 := by
      apply (cancel_mono
        (((((Ψ.mapHomologicalComplex (.up ℤ)).obj K).sc n).mapHomologyIso G).inv ≫
          HomologicalComplex.homologyMap
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (Ψ ⋙ G)) (.up ℤ)).hom.app K) n)).1
      simpa only [zero_comp] using h
    apply G.map_injective
    simpa only [G.map_zero] using hg
  · intro h
    rw [coefficientArrowPolynomialReadout_postFunctor, h, G.map_zero, zero_comp]

/-- **The native polynomial original kernels agree after an exact faithful postfunctor.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau$, additive exact faithful $G$, arbitrary $P$, integer $K$,
$n\in\mathbb Z$, actual native arrow endomorphism $a$, finite $A$ and
integer weights $c$. The native original polynomial kernel equals the direct
kernel for native `mapArrow`/`mapEnd` image $a_G$.
The preceding actual zero criterion proves equality on the original class group.

Source: derived here. -/
lemma coefficientArrowPolynomialReadout_postFunctor_kernel [G.Faithful] :
    (coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c).ker =
      (coefficientArrowPolynomialReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n
        ((((Functor.whiskeringRight C D E).obj G).mapArrow.mapEnd (Arrow.mk τ)) a) A c).ker := by
  ext x
  exact (coefficientArrowPolynomialReadout_postFunctor_zero_iff Φ Ψ τ G P K n a A c x).symm

/-- **The native postfunctor polynomial image factors through the original polynomial kernel quotient.**
For abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau$, additive exact $G$, arbitrary $P$, integer $K$, $n\in\mathbb Z$,
actual native $a$, finite $A$ and integer weights $c$, the native quotient by
the original polynomial kernel maps to the actual range of the direct $a_G$
polynomial readout. It sends $[x]$ to that original compared range generator;
zero preservation earns descent without faithfulness or fullness.

Source: derived here. -/
def coefficientArrowPolynomialReadout_postFunctor_range_factor :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n ⧸
      (coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c).ker →+
        (coefficientArrowPolynomialReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n
          ((((Functor.whiskeringRight C D E).obj G).mapArrow.mapEnd (Arrow.mk τ)) a) A c).range :=
  QuotientAddGroup.lift (coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c).ker
    (coefficientArrowPolynomialReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n
      ((((Functor.whiskeringRight C D E).obj G).mapArrow.mapEnd (Arrow.mk τ)) a) A c).rangeRestrict (by
      intro x hx
      apply Subtype.ext
      rw [coefficientArrowPolynomialReadout_postFunctor, hx, G.map_zero, zero_comp])

/-- **The actual native polynomial postfunctor factor retains each original generator.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau$, additive exact $G$, arbitrary $P$, integer $K$, $n\in\mathbb Z$,
native $a$, finite $A$, integer weights $c$ and original $x$.
The native factor sends $[x]$ to the range-restricted direct $a_G$ polynomial
readout of the same original class. This is its literal quotient-lift characteristic.

Source: derived here. -/
lemma coefficientArrowPolynomialReadout_postFunctor_range_factor_mk
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientArrowPolynomialReadout_postFunctor_range_factor Φ Ψ τ G P K n a A c
        (QuotientAddGroup.mk x) =
      (coefficientArrowPolynomialReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n
        ((((Functor.whiskeringRight C D E).obj G).mapArrow.mapEnd (Arrow.mk τ)) a) A c).rangeRestrict x := rfl

/-- **Every actual native postfunctor polynomial image has an original quotient preimage.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau$, additive exact $G$, arbitrary $P$, integer $K$, $n\in\mathbb Z$,
native $a$, finite $A$ and integer weights $c$. The specified native polynomial
image factor is surjective onto its actual compared range. Each original range
witness supplies the same native original quotient generator, without fullness.

Source: derived here. -/
lemma coefficientArrowPolynomialReadout_postFunctor_range_factor_surjective :
    Function.Surjective
      (coefficientArrowPolynomialReadout_postFunctor_range_factor Φ Ψ τ G P K n a A c) := by
  intro z
  obtain ⟨x, hx⟩ := z.property
  refine ⟨QuotientAddGroup.mk x, ?_⟩
  apply Subtype.ext
  exact hx

/-- **Faithfulness makes the actual native postfunctor polynomial image factor injective.**
For abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau$, additive exact faithful $G$, arbitrary $P$, integer $K$,
$n\in\mathbb Z$, native $a$, finite $A$ and integer weights $c$, the
specified polynomial image factor is injective. Equal compared images kill the
direct polynomial readout of the original difference; the proved native kernel
reflection makes the two original quotient classes equal, without a group factory.

Source: derived here. -/
lemma coefficientArrowPolynomialReadout_postFunctor_range_factor_injective [G.Faithful] :
    Function.Injective
      (coefficientArrowPolynomialReadout_postFunctor_range_factor Φ Ψ τ G P K n a A c) := by
  intro z z' h
  refine Quotient.inductionOn₂ z z' (fun x y h => ?_) h
  have hh : coefficientArrowPolynomialReadout (Φ ⋙ G) (Ψ ⋙ G)
      (Functor.whiskerRight τ G) P K n
      ((((Functor.whiskeringRight C D E).obj G).mapArrow.mapEnd (Arrow.mk τ)) a) A c x =
    coefficientArrowPolynomialReadout (Φ ⋙ G) (Ψ ⋙ G) (Functor.whiskerRight τ G) P K n
      ((((Functor.whiskeringRight C D E).obj G).mapArrow.mapEnd (Arrow.mk τ)) a) A c y :=
    congrArg (fun w => w.val) h
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c (x - y) = 0
  apply (coefficientArrowPolynomialReadout_postFunctor_zero_iff Φ Ψ τ G P K n a A c (x - y)).1
  simp only [map_sub, hh, sub_self]

/-- **The actual native postfunctor polynomial factor is bijective onto its specified image.**
Fix abelian $C,D,E$ with six independent worlds, additive $\Phi,\Psi$,
native $\tau$, additive exact faithful $G$, arbitrary $P$, integer $K$,
$n\in\mathbb Z$, native $a$, finite $A$ and integer weights $c$.
The original native polynomial kernel quotient maps bijectively to the actual
direct polynomial image. Original witnesses give surjectivity and native faithful
kernel reflection gives injectivity; the larger mapped Hom group is not identified.

Source: derived here. -/
lemma coefficientArrowPolynomialReadout_postFunctor_range_factor_bijective [G.Faithful] :
    Function.Bijective
      (coefficientArrowPolynomialReadout_postFunctor_range_factor Φ Ψ τ G P K n a A c) :=
  ⟨coefficientArrowPolynomialReadout_postFunctor_range_factor_injective Φ Ψ τ G P K n a A c,
    coefficientArrowPolynomialReadout_postFunctor_range_factor_surjective Φ Ψ τ G P K n a A c⟩

end CochainComplex.HomComplex

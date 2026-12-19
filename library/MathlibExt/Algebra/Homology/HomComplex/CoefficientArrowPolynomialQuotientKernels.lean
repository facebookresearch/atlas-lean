/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowPolynomialMorphism
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Native quotient factors of finite-polynomial coefficient readout kernels

Finite signed integer polynomial actions give actual additive readout maps.
An actual split coefficient-arrow intertwiner compares their native kernels and
earns quotient descent to the compared polynomial readout and its range. Original
class characteristics retain the polynomial operator, without presuming a lifted
original endomorphism or constructing another comparison isomorphism.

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
  (P : C) (K : CochainComplex C ℤ) (n : ℤ)

/-- **The actual finite integer polynomial gives an additive coefficient readout.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, native
$\tau:\Phi\to\Psi$, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$,
native $a\in\operatorname{End}(\operatorname{Arrow.mk}\tau)$, finite
$A\subset\mathbb N$ and integer weights $c$. The additive map sends original
$x$ to $r_\tau(x);\sum_{i\in A}c_iH^n(a_R(K))^i$.
Additivity of the original readout and composition earn this map without exactness
or mapped-projectivity assumptions.

Source: derived here. -/
def coefficientArrowPolynomialReadout (a : End (Arrow.mk τ))
    (A : Finset ℕ) (c : ℕ → ℤ) :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n →+
      (Φ.obj P ⟶ ((Ψ.mapHomologicalComplex (.up ℤ)).obj K).homology n) where
  toFun x := coefficientHomologyReadout Φ Ψ τ P K n x ≫
    (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
      ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom)
  map_zero' := by rw [map_zero, zero_comp]
  map_add' x y := by rw [map_add, add_comp]

variable (Φ' Ψ' : C ⥤ D) [Φ'.Additive] [Ψ'.Additive] (κ : Φ' ⟶ Ψ')
  (s : Arrow.mk τ ⟶ Arrow.mk κ) (a : End (Arrow.mk τ)) (b : End (Arrow.mk κ))
  (hab : a.asHom ≫ s = s ≫ b.asHom) (u : Φ' ⟶ Φ) (v : Ψ' ⟶ Ψ)
  (hu : u ≫ s.left = 𝟙 Φ') (hv : s.right ≫ v = 𝟙 Ψ)
  (A : Finset ℕ) (c : ℕ → ℤ)

include hab hu hv

/-- **The structurally split polynomial readouts have equal native original kernels.**
For abelian $C,D$ with independent worlds, four additive coefficient functors,
native split $s:\tau\to\kappa$, actual intertwining endomorphisms $a,b$,
arbitrary $P$, integer complex $K$, $n\in\mathbb Z$, finite $A$ and signed
integer weights $c$, the actual additive polynomial readout kernels agree.
The native split-polynomial comparison gives equality as original additive subgroups;
no source-component endomorphism lift is assumed.

Source: derived here. -/
lemma coefficientArrowPolynomialReadout_ker_eq :
    (coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c).ker =
      (coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c).ker := by
  ext x
  exact coefficientHomologyReadout_split_arrow_polynomial_zero_iff
    Φ Ψ Φ' Ψ' τ κ s a b hab u v hu hv P K n A c x

/-- **The native quotient by the original polynomial kernel descends to the compared readout.**
Fix abelian $C,D$ with independent worlds, four additive coefficient functors,
native split intertwiner $s:a\to b$ over $\tau,\kappa$, arbitrary $P$, integer
complex $K$, $n\in\mathbb Z$, finite $A$ and integer weights $c$.
The native original quotient by $\ker(r_\tau;p(T_a))$ maps additively to the
compared target, sending $[x]$ to $r_\kappa(x);p(T_b)$.
The actual equality of polynomial kernels proves descent.

Source: derived here. -/
def coefficientArrowPolynomialReadout_compared_quotient_factor :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n ⧸
      (coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c).ker →+
        (Φ'.obj P ⟶ ((Ψ'.mapHomologicalComplex (.up ℤ)).obj K).homology n) :=
  QuotientAddGroup.lift (coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c).ker
    (coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c) (by
      intro x hx
      exact (coefficientHomologyReadout_split_arrow_polynomial_zero_iff
        Φ Ψ Φ' Ψ' τ κ s a b hab u v hu hv P K n A c x).1 hx)

/-- **The actual polynomial quotient factor retains every original class characteristic.**
For abelian $C,D$ with independent worlds, four additive coefficient functors,
native split intertwiner, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$,
finite polynomial data and original class $x$, the descended map sends $[x]$
to the actual compared polynomial readout. This is the native quotient-lift
characteristic, not an assumed output isomorphism.

Source: derived here. -/
lemma coefficientArrowPolynomialReadout_compared_quotient_factor_mk
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientArrowPolynomialReadout_compared_quotient_factor
        Φ Ψ τ P K n Φ' Ψ' κ s a b hab u v hu hv A c (QuotientAddGroup.mk x) =
      coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c x := rfl

/-- **The polynomial quotient has an actual range-valued compared factor.**
Fix abelian $C,D$ with independent worlds, four additive coefficient functors,
native split intertwiner, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$
and finite signed polynomial data. The native quotient by the first polynomial
kernel maps additively to the actual range of the compared polynomial readout.
Membership and descent come from the original class map and equal native kernels.

Source: derived here. -/
def coefficientArrowPolynomialReadout_compared_range_factor :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n ⧸
      (coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c).ker →+
        (coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c).range :=
  QuotientAddGroup.lift (coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c).ker
    (coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c).rangeRestrict (by
      intro x hx
      apply Subtype.ext
      exact (coefficientHomologyReadout_split_arrow_polynomial_zero_iff
        Φ Ψ Φ' Ψ' τ κ s a b hab u v hu hv P K n A c x).1 hx)

/-- **The actual polynomial range factor sends native original generators to compared images.**
For abelian $C,D$ with independent worlds, four additive coefficient functors,
native split intertwiner, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$,
finite signed polynomial and original class $x$, the range factor sends $[x]$
to the native range-restricted compared polynomial readout of $x$.
The statement retains the actual original generator and target range.

Source: derived here. -/
lemma coefficientArrowPolynomialReadout_compared_range_factor_mk
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientArrowPolynomialReadout_compared_range_factor
        Φ Ψ τ P K n Φ' Ψ' κ s a b hab u v hu hv A c (QuotientAddGroup.mk x) =
      (coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c).rangeRestrict x := rfl

/-- **Every actual compared polynomial image has an original quotient preimage.**
Fix abelian $C,D$ with independent worlds, four additive coefficient functors,
native split intertwiner, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$
and finite signed polynomial data. The compared polynomial range factor is
surjective: each native range witness supplies the same original class in the quotient.
No surjectivity onto the larger mapped-class or Hom group is asserted.

Source: derived here. -/
lemma coefficientArrowPolynomialReadout_compared_range_factor_surjective :
    Function.Surjective (coefficientArrowPolynomialReadout_compared_range_factor
      Φ Ψ τ P K n Φ' Ψ' κ s a b hab u v hu hv A c) := by
  intro z
  obtain ⟨x, hx⟩ := z.property
  refine ⟨QuotientAddGroup.mk x, ?_⟩
  rw [coefficientArrowPolynomialReadout_compared_range_factor_mk]
  apply Subtype.ext
  exact hx

end CochainComplex.HomComplex

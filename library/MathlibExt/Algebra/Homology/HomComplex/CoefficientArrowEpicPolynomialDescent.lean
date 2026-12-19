/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEpicSourceKernelDescent
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowPolynomialQuotientKernels

/-!
# Finite-polynomial kernel descent with an epic source component

The actual coefficient-arrow polynomial rectangle sends the original polynomial
kernel into the compared kernel when the source component is epic. Native
quotient descent reaches the actual compared polynomial image. An actual target
retraction makes this factor injective. The source component needs no section,
and the coefficients need only be additive.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ Φ' Ψ' : C ⥤ D) [Φ.Additive] [Ψ.Additive] [Φ'.Additive] [Ψ'.Additive]
  (τ : Φ ⟶ Ψ) (κ : Φ' ⟶ Ψ') (s : Arrow.mk τ ⟶ Arrow.mk κ)
  (a : End (Arrow.mk τ)) (b : End (Arrow.mk κ)) (hab : a.asHom ≫ s = s ≫ b.asHom)
  (P : C) (K : CochainComplex C ℤ) (n : ℤ) (A : Finset ℕ) (c : ℕ → ℤ)

include hab

/-- **The actual epic source preserves finite-polynomial coefficient kernels.**
Fix abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$, actual $a;s=s;b$, epic $s_L(P)$, arbitrary original
$P$, integer complex $K$, $n\in\mathbb Z$, finite $A\subset\mathbb N$
and integer weights $c$. Then $\ker(r_\tau;p(T_a))\subseteq\ker(r_\kappa;p(T_b))$.
The actual finite-polynomial rectangle and epic cancellation prove the inclusion
without a source section or exactness hypothesis.

Source: derived here. -/
lemma coefficientArrow_epic_polynomial_kernel_le [Epi (s.left.app P)] :
    (coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c).ker ≤
      (coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c).ker := by
  intro x hx
  have hs := coefficientHomologyReadout_arrow_polynomial_morphism
    Φ Ψ Φ' Ψ' τ κ s a b hab P K n A c x
  change coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c x ≫
      HomologicalComplex.homologyMap ((s.right.mapHomologicalComplex (.up ℤ)).app K) n =
    s.left.app P ≫ coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c x at hs
  apply (cancel_epi (s.left.app P)).1
  simpa only [hx, zero_comp, comp_zero] using hs.symm

/-- **The epic-source polynomial quotient has an actual compared-image factor.**
For abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$, actual intertwining $a,b$, epic $s_L(P)$, arbitrary $P$,
integer complex $K$, $n\in\mathbb Z$ and finite signed polynomial data,
the native original quotient by $\ker(r_\tau;p(T_a))$ maps to the actual range
of $r_\kappa;p(T_b)$ by its original class formula.
Kernel inclusion earns descent, without choosing a source section.

Source: derived here. -/
def coefficientArrow_epic_polynomial_range_factor [Epi (s.left.app P)] :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n ⧸
      (coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c).ker →+
        (coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c).range :=
  QuotientAddGroup.lift (coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c).ker
    (coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c).rangeRestrict (by
      intro x hx
      apply Subtype.ext
      exact coefficientArrow_epic_polynomial_kernel_le
        Φ Ψ Φ' Ψ' τ κ s a b hab P K n A c hx)

/-- **The actual epic polynomial factor retains every original compared generator.**
Fix abelian $C,D$ with independent worlds, four additive coefficients, native
intertwining square $s:a\to b$ with epic $s_L(P)$, arbitrary $P$, integer
complex $K$, $n\in\mathbb Z$, finite signed polynomial data and original $x$.
The native factor sends $[x]$ to $(r_\kappa(x);p(T_b))^{\mathrm{range}}$.
This is its literal original quotient characteristic.

Source: derived here. -/
lemma coefficientArrow_epic_polynomial_range_factor_mk [Epi (s.left.app P)]
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientArrow_epic_polynomial_range_factor Φ Ψ Φ' Ψ' τ κ s a b hab P K n A c
        (QuotientAddGroup.mk x) =
      (coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c).rangeRestrict x := rfl

/-- **Every compared polynomial image has an actual original quotient preimage.**
For abelian $C,D$ with independent worlds, four additive coefficients, native
intertwining square with epic original source component, arbitrary $P$, integer
complex $K$, $n\in\mathbb Z$ and finite signed polynomial data, the native
compared-image factor is surjective. Each actual range witness gives the same
original class in the quotient; no larger mapped-class lift is asserted.

Source: derived here. -/
lemma coefficientArrow_epic_polynomial_range_factor_surjective [Epi (s.left.app P)] :
    Function.Surjective (coefficientArrow_epic_polynomial_range_factor
      Φ Ψ Φ' Ψ' τ κ s a b hab P K n A c) := by
  intro z
  obtain ⟨x, hx⟩ := z.property
  refine ⟨QuotientAddGroup.mk x, ?_⟩
  apply Subtype.ext
  exact hx

variable (v : Ψ' ⟶ Ψ) (hv : s.right ≫ v = 𝟙 Ψ)

include hv

/-- **An actual target retraction makes the epic polynomial kernels equal.**
Fix abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$ with epic $s_L(P)$, actual intertwining $a,b$, and natural
$v:\Psi'\to\Psi$ with $s_R;v=\mathrm{id}$. For arbitrary $P$, integer
complex $K$, $n\in\mathbb Z$ and finite signed polynomial data,
$\ker(r_\tau;p(T_a))=\ker(r_\kappa;p(T_b))$.
The native homology of the actual target retraction proves the reverse inclusion.

Source: derived here. -/
lemma coefficientArrow_epic_polynomial_kernel_eq [Epi (s.left.app P)] :
    (coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c).ker =
      (coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c).ker := by
  have hK : (s.right.mapHomologicalComplex (.up ℤ)).app K ≫
      (v.mapHomologicalComplex (.up ℤ)).app K =
      𝟙 ((Ψ.mapHomologicalComplex (.up ℤ)).obj K) := by
    have h := congrArg (fun θ : Ψ ⟶ Ψ => (θ.mapHomologicalComplex (.up ℤ)).app K) hv
    simpa only [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app,
      NatTrans.mapHomologicalComplex_id, NatTrans.id_app] using h
  ext x
  constructor
  · exact coefficientArrow_epic_polynomial_kernel_le Φ Ψ Φ' Ψ' τ κ s a b hab P K n A c
  · intro hx
    have hs := coefficientHomologyReadout_arrow_polynomial_morphism
      Φ Ψ Φ' Ψ' τ κ s a b hab P K n A c x
    change coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c x ≫
        HomologicalComplex.homologyMap ((s.right.mapHomologicalComplex (.up ℤ)).app K) n =
      s.left.app P ≫ coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c x at hs
    rw [hx, comp_zero] at hs
    have h := congrArg (fun f => f ≫
      HomologicalComplex.homologyMap ((v.mapHomologicalComplex (.up ℤ)).app K) n) hs
    simpa only [Category.assoc, ← HomologicalComplex.homologyMap_comp, hK,
      HomologicalComplex.homologyMap_id, Category.comp_id, zero_comp] using h

/-- **The actual retracted-target polynomial image factor is injective.**
For abelian $C,D$ with independent worlds, four additive coefficients, native
intertwining square with epic $s_L(P)$ and actual target retraction $v$, arbitrary
$P$, integer complex $K$, $n\in\mathbb Z$ and finite signed polynomial data,
the native original-quotient factor into the compared polynomial range is injective.
Equality of compared images puts the original difference in the equal native kernel.

Source: derived here. -/
lemma coefficientArrow_epic_polynomial_range_factor_injective [Epi (s.left.app P)] :
    Function.Injective (coefficientArrow_epic_polynomial_range_factor
      Φ Ψ Φ' Ψ' τ κ s a b hab P K n A c) := by
  intro z z' h
  refine Quotient.inductionOn₂ z z' (fun x y h => ?_) h
  have hh : coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c x =
      coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c y := congrArg (fun w => w.val) h
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [coefficientArrow_epic_polynomial_kernel_eq Φ Ψ Φ' Ψ' τ κ s a b hab P K n A c v hv]
  change coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c (x - y) = 0
  simp only [map_sub, hh, sub_self]

end CochainComplex.HomComplex

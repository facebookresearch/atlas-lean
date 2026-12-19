/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowPolynomialQuotientKernels

/-!
# Injectivity of the actual compared polynomial quotient factor

The actual split polynomial square identifies the original readout kernels.
The compared native quotient factor is therefore injective: equality of two
compared readouts makes their original difference lie in the original kernel.
Together with the original range witnesses, this makes the specified range-valued
factor bijective, without adding a group-isomorphism factory.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ)
  (P : C) (K : CochainComplex C ℤ) (n : ℤ)
  (Φ' Ψ' : C ⥤ D) [Φ'.Additive] [Ψ'.Additive] (κ : Φ' ⟶ Ψ')
  (s : Arrow.mk τ ⟶ Arrow.mk κ) (a : End (Arrow.mk τ)) (b : End (Arrow.mk κ))
  (hab : a.asHom ≫ s = s ≫ b.asHom) (u : Φ' ⟶ Φ) (v : Ψ' ⟶ Ψ)
  (hu : u ≫ s.left = 𝟙 Φ') (hv : s.right ≫ v = 𝟙 Ψ)
  (A : Finset ℕ) (c : ℕ → ℤ)

include hab hu hv

/-- **The actual compared finite-polynomial factor is injective on its native kernel quotient.**
Fix abelian $C,D$ with independent worlds, four additive coefficient functors,
native split $s:\tau\to\kappa$ with actual $u,v$, intertwined arrow
endomorphisms $a,b$, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$,
finite $A\subset\mathbb N$ and integer weights $c$.
The specified map $[x]\mapsto r_\kappa(x);p(T_b)$ from the original quotient
by $\ker(r_\tau;p(T_a))$ is injective. The actual equality of polynomial
kernels puts an original difference in the original kernel.

Source: derived here. -/
lemma coefficientArrowPolynomialReadout_compared_quotient_factor_injective :
    Function.Injective (coefficientArrowPolynomialReadout_compared_quotient_factor
      Φ Ψ τ P K n Φ' Ψ' κ s a b hab u v hu hv A c) := by
  intro z z' h
  refine Quotient.inductionOn₂ z z' (fun x y h => ?_) h
  change coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c x =
    coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c y at h
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change coefficientArrowPolynomialReadout Φ Ψ τ P K n a A c (x - y) = 0
  apply (coefficientHomologyReadout_split_arrow_polynomial_zero_iff
    Φ Ψ Φ' Ψ' τ κ s a b hab u v hu hv P K n A c (x - y)).2
  change coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c (x - y) = 0
  simp only [map_sub, h, sub_self]

/-- **The actual range-valued polynomial factor is injective on the same original quotient.**
For abelian $C,D$ with independent worlds, four additive coefficients, actual
split intertwiner $s:a\to b$, arbitrary $P$, integer complex $K$,
$n\in\mathbb Z$ and finite signed polynomial data, the range-valued factor
$[x]\mapsto(r_\kappa(x);p(T_b))^{\mathrm{range}}$ is injective.
Equality in the native range gives equality of the actual compared readouts,
so the preceding original quotient injectivity applies.

Source: derived here. -/
lemma coefficientArrowPolynomialReadout_compared_range_factor_injective :
    Function.Injective (coefficientArrowPolynomialReadout_compared_range_factor
      Φ Ψ τ P K n Φ' Ψ' κ s a b hab u v hu hv A c) := by
  intro z z' h
  refine Quotient.inductionOn₂ z z' (fun x y h => ?_) h
  apply coefficientArrowPolynomialReadout_compared_quotient_factor_injective
    Φ Ψ τ P K n Φ' Ψ' κ s a b hab u v hu hv A c
  change coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c x =
    coefficientArrowPolynomialReadout Φ' Ψ' κ P K n b A c y
  exact congrArg (fun w => w.val) h

/-- **The actual finite-polynomial quotient factor is bijective onto its specified native range.**
Fix abelian $C,D$ with independent worlds, four additive coefficients, native
split intertwiner, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$
and finite signed polynomial data. The original quotient by
$\ker(r_\tau;p(T_a))$ maps bijectively to
$\operatorname{range}(r_\kappa;p(T_b))$ by its actual class formula.
Injectivity uses the original kernel difference; surjectivity uses an actual
original range witness. No larger Hom or mapped-class group is identified.

Source: derived here. -/
lemma coefficientArrowPolynomialReadout_compared_range_factor_bijective :
    Function.Bijective (coefficientArrowPolynomialReadout_compared_range_factor
      Φ Ψ τ P K n Φ' Ψ' κ s a b hab u v hu hv A c) :=
  ⟨coefficientArrowPolynomialReadout_compared_range_factor_injective
      Φ Ψ τ P K n Φ' Ψ' κ s a b hab u v hu hv A c,
    coefficientArrowPolynomialReadout_compared_range_factor_surjective
      Φ Ψ τ P K n Φ' Ψ' κ s a b hab u v hu hv A c⟩

end CochainComplex.HomComplex

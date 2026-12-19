/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEpicPolynomialDescent
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutAdditiveQuotientTransport
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowNativeQuotientFactors
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowPolynomialQuotientKernels
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutSourceComplexQuotients

/-!
# Canonical compatibility of the weaker epic-source quotient operations

An actual source section earns the epic component needed by the weaker kernel
criterion. On these common inputs the new image factors are exactly the existing
split factors, including their finite-polynomial forms. The additive original
source-complex quotient operation likewise agrees with the existing exact-target
operation whenever that older interface is applicable. All equalities use the
original generator formulas, without identifying an unproved comparison map.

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

/-- **An actual original coefficient source section earns its native epimorphism.**
Fix abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$, actual natural $u:\Phi'\to\Phi$ with
$u;s_L=\mathrm{id}_{\Phi'}$, and arbitrary original $P$.
Then the actual $s_L(P)$ is epic. Its component composite with $u_P$ is the
native identity, so native epimorphism cancellation supplies the required instance.
No source-epimorphism outcome is supplied as an additional premise.

Source: derived here. -/
lemma coefficientArrow_source_section_epi (u : Φ' ⟶ Φ)
    (hu : u ≫ s.left = 𝟙 Φ') (P : C) : Epi (s.left.app P) := by
  have hP : u.app P ≫ s.left.app P = 𝟙 (Φ'.obj P) :=
    congrArg (fun θ : Φ' ⟶ Φ' => θ.app P) hu
  letI : Epi (u.app P ≫ s.left.app P) := by rw [hP]; infer_instance
  exact epi_of_epi (u.app P) (s.left.app P)

section Split

variable (u : Φ' ⟶ Φ) (v : Ψ' ⟶ Ψ)
  (hu : u ≫ s.left = 𝟙 Φ') (hv : s.right ≫ v = 𝟙 Ψ)
  (P : C) (K : CochainComplex C ℤ) (n : ℤ)

include hu in
private instance split_source_epi : Epi (s.left.app P) :=
  coefficientArrow_source_section_epi Φ Ψ Φ' Ψ' τ κ s u hu P

include hu hv

/-- **The weaker epic-source factor is the published split-image quotient factor on common inputs.**
For abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$, actual $u;s_L=\mathrm{id}$ and $s_R;v=\mathrm{id}$,
arbitrary original $P$, integer complex $K$ and $n\in\mathbb Z$, the actual
epic-source native factor equals the published split-image factor from the
original $r_\tau$ kernel quotient to $\operatorname{range}(r_\kappa)$.
Both send every original $[x]$ to the same $r_\kappa^{\mathrm{range}}(x)$.

Source: derived here. -/
lemma coefficientArrow_epic_factor_eq_split_factor :
    coefficientArrow_epic_source_range_factor Φ Ψ Φ' Ψ' τ κ s P K n =
      coefficientArrowReadout_compared_range_quotient_factor Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n := by
  apply AddMonoidHom.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro x
  simp only [coefficientArrow_epic_source_range_factor_mk,
    coefficientArrowReadout_compared_range_quotient_factor_mk]

/-- **The weaker epic polynomial factor is the published split-polynomial factor on common inputs.**
Fix abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$, actual source section $u$ and target retraction $v$,
intertwined native arrow endomorphisms $a,b$ with $a;s=s;b$, arbitrary $P$,
integer complex $K$, $n\in\mathbb Z$, finite $A$ and integer weights $c$.
The actual epic-source polynomial factor equals the published split-polynomial
range factor. Their native original generator is the same compared polynomial readout.

Source: derived here. -/
lemma coefficientArrow_epic_polynomial_factor_eq_split_factor
    (a : End (Arrow.mk τ)) (b : End (Arrow.mk κ)) (hab : a.asHom ≫ s = s ≫ b.asHom)
    (A : Finset ℕ) (c : ℕ → ℤ) :
    coefficientArrow_epic_polynomial_range_factor Φ Ψ Φ' Ψ' τ κ s a b hab P K n A c =
      coefficientArrowPolynomialReadout_compared_range_factor
        Φ Ψ τ P K n Φ' Ψ' κ s a b hab u v hu hv A c := by
  apply AddMonoidHom.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro x
  simp only [coefficientArrow_epic_polynomial_range_factor_mk,
    coefficientArrowPolynomialReadout_compared_range_factor_mk]

end Split

/-- **The additive source-complex quotient operation retains the published exact-target map.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, native
$\tau:\Phi\to\Psi$, an exact target $\Psi$, original projective $P',P$,
$g:P'\to P$, integer complexes $K,L$, $q:K\to L$ and $n\in\mathbb Z$,
the additive native quotient operation equals the published exact-target quotient map.
The older hypotheses only make that existing interface applicable; both actual
maps send every original $[x]$ to $[q_*g^*x]$.

Source: derived here. -/
lemma coefficientReadout_additive_quotient_eq_published
    [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
    {P P' : C} [Projective P] [Projective P'] (g : P' ⟶ P)
    {K L : CochainComplex C ℤ} (q : K ⟶ L) (n : ℤ) :
    coefficientReadout_additive_source_complex_quotient Φ Ψ τ g q n =
      coefficientReadout_source_complex_quotient Φ Ψ τ g q n := by
  apply AddMonoidHom.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro x
  simp only [coefficientReadout_additive_source_complex_quotient_mk,
    coefficientReadout_source_complex_quotient_mk]

end CochainComplex.HomComplex

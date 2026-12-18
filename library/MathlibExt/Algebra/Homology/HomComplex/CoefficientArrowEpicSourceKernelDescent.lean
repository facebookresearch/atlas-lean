/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowMorphismReadout
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Actual coefficient-kernel descent with an epic source component

An epic original source component of a coefficient-arrow square already preserves
the actual readout kernel. Its native original kernel quotient therefore has a
surjective factor onto the compared image. An actual target retraction makes
that same factor injective. No source section, fullness or mapped-source
projectivity is required, and no comparison of the larger Hom groups is made.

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
  (P : C) (K : CochainComplex C ℤ) (n : ℤ)

/-- **An actual epic source component preserves the coefficient readout kernel.**
Fix abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$, arbitrary original $P$, integer complex $K$ and
$n\in\mathbb Z$. If the actual $s_L(P)$ is epic, then
$\ker r_{\tau,P,K,n}\subseteq\ker r_{\kappa,P,K,n}$.
The original coefficient-arrow rectangle and epic cancellation prove the inclusion
without choosing a source section or assuming exactness.

Source: derived here. -/
lemma coefficientArrow_epic_source_kernel_le [Epi (s.left.app P)] :
    (coefficientHomologyReadout Φ Ψ τ P K n).ker ≤
      (coefficientHomologyReadout Φ' Ψ' κ P K n).ker := by
  intro x hx
  have hs := coefficientHomologyReadout_arrow_morphism Φ Ψ Φ' Ψ' τ κ s P K n x
  apply (cancel_epi (s.left.app P)).1
  simpa only [hx, zero_comp, comp_zero] using hs.symm

/-- **The epic-source square gives an actual compared-image factor of the original quotient.**
For abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$, arbitrary $P$, integer complex $K$ and $n\in\mathbb Z$,
assume only that $s_L(P)$ is epic. The native quotient by $\ker r_\tau$ maps
additively to $\operatorname{range}(r_\kappa)$ by $[x]\mapsto r_\kappa(x)$.
The preceding actual kernel inclusion earns descent; the target image has its
actual original class witness, without a source-section premise.

Source: derived here. -/
def coefficientArrow_epic_source_range_factor [Epi (s.left.app P)] :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n ⧸
      (coefficientHomologyReadout Φ Ψ τ P K n).ker →+
        (coefficientHomologyReadout Φ' Ψ' κ P K n).range :=
  QuotientAddGroup.lift (coefficientHomologyReadout Φ Ψ τ P K n).ker
    (coefficientHomologyReadout Φ' Ψ' κ P K n).rangeRestrict (by
      intro x hx
      apply Subtype.ext
      exact coefficientArrow_epic_source_kernel_le Φ Ψ Φ' Ψ' τ κ s P K n hx)

/-- **The actual epic-source quotient factor retains every original compared image.**
Fix abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$ with epic $s_L(P)$, arbitrary $P$, integer complex $K$,
$n\in\mathbb Z$ and original $x$. The preceding native factor sends $[x]$
to $r_\kappa^{\mathrm{range}}(x)$ by the literal native quotient-lift formula.

Source: derived here. -/
lemma coefficientArrow_epic_source_range_factor_mk [Epi (s.left.app P)]
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientArrow_epic_source_range_factor Φ Ψ Φ' Ψ' τ κ s P K n
        (QuotientAddGroup.mk x) =
      (coefficientHomologyReadout Φ' Ψ' κ P K n).rangeRestrict x := rfl

/-- **The actual epic-source quotient factor reaches every compared image.**
For abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$ with epic $s_L(P)$, arbitrary $P$, integer complex $K$
and $n\in\mathbb Z$, the native compared-image factor is surjective.
Each actual range witness provides the same original class in the quotient;
this asserts surjectivity onto the image, with no larger mapped-class lift.

Source: derived here. -/
lemma coefficientArrow_epic_source_range_factor_surjective [Epi (s.left.app P)] :
    Function.Surjective (coefficientArrow_epic_source_range_factor Φ Ψ Φ' Ψ' τ κ s P K n) := by
  intro z
  obtain ⟨x, hx⟩ := z.property
  refine ⟨QuotientAddGroup.mk x, ?_⟩
  apply Subtype.ext
  exact hx

variable (v : Ψ' ⟶ Ψ) (hv : s.right ≫ v = 𝟙 Ψ)

include hv

/-- **An actual target retraction makes the epic-source readout kernels equal.**
Fix abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$, arbitrary $P$, integer complex $K$ and $n\in\mathbb Z$.
Assume $s_L(P)$ epic and actual natural $v:\Psi'\to\Psi$ with
$s_R;v=\mathrm{id}_\Psi$. Then the original readout kernels are equal.
Epic cancellation gives one inclusion; the native homology of the actual target
retraction gives the other, without a source section or exactness.

Source: derived here. -/
lemma coefficientArrow_epic_source_retracted_target_kernel_eq [Epi (s.left.app P)] :
    (coefficientHomologyReadout Φ Ψ τ P K n).ker =
      (coefficientHomologyReadout Φ' Ψ' κ P K n).ker := by
  have hK : (s.right.mapHomologicalComplex (.up ℤ)).app K ≫
      (v.mapHomologicalComplex (.up ℤ)).app K =
      𝟙 ((Ψ.mapHomologicalComplex (.up ℤ)).obj K) := by
    have h := congrArg (fun θ : Ψ ⟶ Ψ => (θ.mapHomologicalComplex (.up ℤ)).app K) hv
    simpa only [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app,
      NatTrans.mapHomologicalComplex_id, NatTrans.id_app] using h
  ext x
  constructor
  · exact coefficientArrow_epic_source_kernel_le Φ Ψ Φ' Ψ' τ κ s P K n
  · intro hx
    have hs := coefficientHomologyReadout_arrow_morphism Φ Ψ Φ' Ψ' τ κ s P K n x
    rw [hx, comp_zero] at hs
    have h := congrArg (fun f => f ≫
      HomologicalComplex.homologyMap ((v.mapHomologicalComplex (.up ℤ)).app K) n) hs
    simpa only [Category.assoc, ← HomologicalComplex.homologyMap_comp, hK,
      HomologicalComplex.homologyMap_id, Category.comp_id, zero_comp] using h

/-- **The actual target retraction makes the epic-source quotient factor injective.**
For abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$, epic $s_L(P)$, actual $v$ with $s_R;v=\mathrm{id}$,
arbitrary $P$, integer complex $K$ and $n\in\mathbb Z$, the specified native
image factor is injective. Equality of compared images puts their original
difference in the equal native kernel; no source inverse is chosen.

Source: derived here. -/
lemma coefficientArrow_epic_source_range_factor_injective [Epi (s.left.app P)] :
    Function.Injective (coefficientArrow_epic_source_range_factor Φ Ψ Φ' Ψ' τ κ s P K n) := by
  intro z z' h
  refine Quotient.inductionOn₂ z z' (fun x y h => ?_) h
  have hh : coefficientHomologyReadout Φ' Ψ' κ P K n x =
      coefficientHomologyReadout Φ' Ψ' κ P K n y := congrArg (fun w => w.val) h
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [coefficientArrow_epic_source_retracted_target_kernel_eq Φ Ψ Φ' Ψ' τ κ s P K n v hv]
  change coefficientHomologyReadout Φ' Ψ' κ P K n (x - y) = 0
  simp only [map_sub, hh, sub_self]

/-- **The actual epic-source quotient factor is bijective onto the compared image.**
Fix abelian $C,D$ with independent worlds, four additive coefficients, native
$s:\tau\to\kappa$, epic $s_L(P)$ and actual target retraction
$v$ with $s_R;v=\mathrm{id}$. For arbitrary $P$, integer complex $K$ and
$n\in\mathbb Z$, the original native kernel quotient maps bijectively to
$\operatorname{range}(r_\kappa)$ by $[x]\mapsto r_\kappa(x)$.
Actual kernel equality earns injectivity and original range witnesses earn
surjectivity, without fullness, exactness, or a source-section premise.

Source: derived here. -/
lemma coefficientArrow_epic_source_range_factor_bijective [Epi (s.left.app P)] :
    Function.Bijective (coefficientArrow_epic_source_range_factor Φ Ψ Φ' Ψ' τ κ s P K n) :=
  ⟨coefficientArrow_epic_source_range_factor_injective Φ Ψ Φ' Ψ' τ κ s P K n v hv,
    coefficientArrow_epic_source_range_factor_surjective Φ Ψ Φ' Ψ' τ κ s P K n⟩

end CochainComplex.HomComplex

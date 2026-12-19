/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowActualReadoutImages
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Native quotient factors of the actual split coefficient readouts

The equal actual readout kernels permit native quotient descent of the compared
readout. Its characteristic is the original class readout, and its range factor
is the explicit native split-image map after the existing range-kernel lift.
This uses canonical quotient and first-isomorphism APIs without another group
comparison factory or a presumed lift of arbitrary mapped morphisms.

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
  (τ : Φ ⟶ Ψ) (κ : Φ' ⟶ Ψ')
  (s : Arrow.mk τ ⟶ Arrow.mk κ) (u : Φ' ⟶ Φ) (v : Ψ' ⟶ Ψ)
  (hu : u ≫ s.left = 𝟙 Φ') (hv : s.right ≫ v = 𝟙 Ψ)
  (P : C) (K : CochainComplex C ℤ) (n : ℤ)

include hu hv

/-- **The native original-kernel quotient descends to the actual compared readout.**
Fix abelian $C,D$ with independent worlds, four additive coefficient functors,
native split $s:\tau\to\kappa$, arbitrary original $P$, integer complex $K$
and $n\in\mathbb Z$. The native quotient of the original cohomology group by
$\ker r_\tau$ maps additively to the compared readout target by $[x]\mapsto r_\kappa(x)$.
The actual split-kernel equality proves descent; no output map is assumed.

Source: derived here. -/
def coefficientArrowReadout_compared_quotient_factor :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n ⧸
      (coefficientHomologyReadout Φ Ψ τ P K n).ker →+
        (Φ'.obj P ⟶ ((Ψ'.mapHomologicalComplex (.up ℤ)).obj K).homology n) :=
  QuotientAddGroup.lift (coefficientHomologyReadout Φ Ψ τ P K n).ker
    (coefficientHomologyReadout Φ' Ψ' κ P K n) (by
      intro x hx
      exact (coefficientHomologyReadout_split_arrow_zero_iff Φ Ψ Φ' Ψ' τ κ
        s u v hu hv P K n x).1 hx)

/-- **The descended native quotient factor retains the actual original class readout.**
For abelian $C,D$ with independent worlds, four additive functors, native split
$s:\tau\to\kappa$, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$ and
original class $x$, the preceding native factor sends the quotient class $[x]$
to $r_\kappa(x)$. This is the literal native quotient-lift characteristic.

Source: derived here. -/
lemma coefficientArrowReadout_compared_quotient_factor_mk
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientArrowReadout_compared_quotient_factor Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n
      (QuotientAddGroup.mk x) = coefficientHomologyReadout Φ' Ψ' κ P K n x := rfl

/-- **The canonical native range-kernel lift followed by the split-image map is a quotient factor.**
Fix abelian $C,D$ with independent worlds, four additive functors, native split
$s:\tau\to\kappa$, arbitrary $P$, integer complex $K$ and $n\in\mathbb Z$.
The existing native lift from the original quotient by $\ker r_\tau$ to
$\operatorname{range}(r_\tau)$, followed by the actual forward range map, gives
an additive factor into $\operatorname{range}(r_\kappa)$.
Both operations are the existing native quotient map and explicit split readout map.

Source: derived here. -/
def coefficientArrowReadout_compared_range_quotient_factor :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n ⧸
      (coefficientHomologyReadout Φ Ψ τ P K n).ker →+
        (coefficientHomologyReadout Φ' Ψ' κ P K n).range :=
  (coefficientArrowReadout_forward_range Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n).comp
    (QuotientAddGroup.rangeKerLift (coefficientHomologyReadout Φ Ψ τ P K n))

/-- **The actual range quotient factor sends every original generator to its native compared image.**
For abelian $C,D$ with independent worlds, four additive functors, native split
$s:\tau\to\kappa$, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$ and
original class $x$, the range quotient factor sends $[x]$ to
$r_\kappa^{\mathrm{range}}(x)$. The native range-kernel lift and the actual
forward range characteristic determine this equation.

Source: derived here. -/
lemma coefficientArrowReadout_compared_range_quotient_factor_mk
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientArrowReadout_compared_range_quotient_factor Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n
        (QuotientAddGroup.mk x) =
      (coefficientHomologyReadout Φ' Ψ' κ P K n).rangeRestrict x := by
  change coefficientArrowReadout_forward_range Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n
      ((coefficientHomologyReadout Φ Ψ τ P K n).rangeRestrict x) = _
  exact coefficientArrowReadout_forward_range_original Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n x

/-- **The actual range quotient factor is bijective by native first-isomorphism and image inverses.**
Fix abelian $C,D$ with independent worlds, four additive functors, native split
$s:\tau\to\kappa$, arbitrary $P$, integer complex $K$ and $n\in\mathbb Z$.
The actual compared range quotient factor is bijective: the native range-kernel
lift is bijective, and the explicit forward range map has the proved actual inverse.
No second group isomorphism factory or mapped-projectivity hypothesis is introduced.

Source: derived here. -/
lemma coefficientArrowReadout_compared_range_quotient_factor_bijective :
    Function.Bijective
      (coefficientArrowReadout_compared_range_quotient_factor
        Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n) :=
  (coefficientArrowReadout_forward_range_bijective Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n).comp
    ⟨QuotientAddGroup.rangeKerLift_injective (coefficientHomologyReadout Φ Ψ τ P K n),
      QuotientAddGroup.rangeKerLift_surjective (coefficientHomologyReadout Φ Ψ τ P K n)⟩

end CochainComplex.HomComplex

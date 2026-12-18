/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.SourceRetractClassQuotient

/-!
# Native Hom-complex homology under an actual source retract

For \(QK\triangleleft QP\) and \(n\in\mathbb Z\), the original Hom-complex
homology objects carry the opposite centralizer modules transported from
their native cohomology-class charts. Restriction and extension act on
these actual homology objects and satisfy the original retract identity.

The native quotient by the homology restriction kernel identifies with
the smaller homology group. This is transport along actual additive
equivalences; no homology functor is asserted to preserve arbitrary kernels.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (K P L : CochainComplex C ℤ) (n : ℤ)
  (r : Retract ((HomotopyCategory.quotient C (.up ℤ)).obj K)
    ((HomotopyCategory.quotient C (.up ℤ)).obj P))

local notation "A" => Subring.centralizer
  ({retractEndProjector r} : Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P)))

/-- **The smaller native homology group has compressed opposite source coefficients.**
Transfer the \(A^{\mathrm{op}}\)-module on the original \(K,L,n\) class group
through the existing native homology-to-class additive equivalence.

Source: derived here.
-/
def sourceRetractSmallerHomologyModule : Module Aᵐᵒᵖ ((HomComplex K L).homology n) := by
  letI := sourceRetractSmallerClassModule K P L n r
  exact (homologyAddEquiv K L n).module Aᵐᵒᵖ

/-- **The larger native homology group retains the original opposite centralizer action.**
For the original \(P,L,n\) Hom complex, the native homology chart transfers
the actual \(A^{\mathrm{op}}\)-module already constructed on classes.

Source: derived here.
-/
def sourceRetractLargerHomologyModule : Module Aᵐᵒᵖ ((HomComplex P L).homology n) := by
  letI := sourceRetractLargerClassModule K P L n r
  exact (homologyAddEquiv P L n).module Aᵐᵒᵖ

/-- **Source restriction acts on the original native Hom-complex homology.**
For \(QK\triangleleft QP\), transport the actual original class restriction
through the native degree-\(n\) homology charts. The map is \(A^{\mathrm{op}}\)-linear.

Source: derived here.
-/
def sourceRetractHomologyRestrict :
    letI := sourceRetractSmallerClassModule K P L n r
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerHomologyModule K P L n r
    letI := sourceRetractLargerHomologyModule K P L n r
    (HomComplex P L).homology n →ₗ[Aᵐᵒᵖ] (HomComplex K L).homology n := by
  letI := sourceRetractSmallerClassModule K P L n r
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerHomologyModule K P L n r
  letI := sourceRetractLargerHomologyModule K P L n r
  let eP := (homologyAddEquiv P L n).linearEquiv Aᵐᵒᵖ
  let eK := (homologyAddEquiv K L n).linearEquiv Aᵐᵒᵖ
  exact eK.symm.toLinearMap.comp ((sourceRetractClassRestrict K P L n r).comp eP.toLinearMap)

/-- **Source extension acts on the original native Hom-complex homology.**
For the same original homology objects and opposite coefficients, transport
the actual class extension through their native additive charts.

Source: derived here.
-/
def sourceRetractHomologyExtend :
    letI := sourceRetractSmallerClassModule K P L n r
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerHomologyModule K P L n r
    letI := sourceRetractLargerHomologyModule K P L n r
    (HomComplex K L).homology n →ₗ[Aᵐᵒᵖ] (HomComplex P L).homology n := by
  letI := sourceRetractSmallerClassModule K P L n r
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerHomologyModule K P L n r
  letI := sourceRetractLargerHomologyModule K P L n r
  let eP := (homologyAddEquiv P L n).linearEquiv Aᵐᵒᵖ
  let eK := (homologyAddEquiv K L n).linearEquiv Aᵐᵒᵖ
  exact eP.symm.toLinearMap.comp ((sourceRetractClassExtend K P L n r).comp eK.toLinearMap)

/-- **The actual homology restriction has the original class reader.**
For a native homology element \(\eta\), its smaller class chart is
the actual class restriction of its original larger class chart.

Source: derived here.
-/
theorem sourceRetractHomologyRestrict_chart (x : (HomComplex P L).homology n) :
    letI := sourceRetractSmallerClassModule K P L n r
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerHomologyModule K P L n r
    letI := sourceRetractLargerHomologyModule K P L n r
    homologyAddEquiv K L n (sourceRetractHomologyRestrict K P L n r x) =
      sourceRetractClassRestrict K P L n r (homologyAddEquiv P L n x) := by
  letI := sourceRetractSmallerClassModule K P L n r
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerHomologyModule K P L n r
  letI := sourceRetractLargerHomologyModule K P L n r
  exact (homologyAddEquiv K L n).apply_symm_apply _

/-- **The actual homology extension has the original class reader.**
For a smaller native homology element, its larger class chart is the actual
class extension of the original smaller class chart.

Source: derived here.
-/
theorem sourceRetractHomologyExtend_chart (x : (HomComplex K L).homology n) :
    letI := sourceRetractSmallerClassModule K P L n r
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerHomologyModule K P L n r
    letI := sourceRetractLargerHomologyModule K P L n r
    homologyAddEquiv P L n (sourceRetractHomologyExtend K P L n r x) =
      sourceRetractClassExtend K P L n r (homologyAddEquiv K L n x) := by
  letI := sourceRetractSmallerClassModule K P L n r
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerHomologyModule K P L n r
  letI := sourceRetractLargerHomologyModule K P L n r
  exact (homologyAddEquiv P L n).apply_symm_apply _

/-- **Restriction after extension is identity on the original native homology.**
For the actual source retract, \(R_H(E_H(\eta))=\eta\) follows from the
original class identity, transported by the native homology chart.

Source: derived here.
-/
theorem sourceRetractHomologyRestrict_extend (x : (HomComplex K L).homology n) :
    letI := sourceRetractSmallerClassModule K P L n r
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerHomologyModule K P L n r
    letI := sourceRetractLargerHomologyModule K P L n r
    sourceRetractHomologyRestrict K P L n r (sourceRetractHomologyExtend K P L n r x) = x := by
  letI := sourceRetractSmallerClassModule K P L n r
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerHomologyModule K P L n r
  letI := sourceRetractLargerHomologyModule K P L n r
  apply (homologyAddEquiv K L n).injective
  rw [sourceRetractHomologyRestrict_chart, sourceRetractHomologyExtend_chart,
    sourceRetractClassRestrict_extend]

/-- **The original native homology restriction is surjective.**
Every smaller homology element is the actual restriction of its extension.
The assertion follows from the native charts rather than exactness of a functor.

Source: derived here.
-/
theorem sourceRetractHomologyRestrict_surjective :
    letI := sourceRetractSmallerClassModule K P L n r
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerHomologyModule K P L n r
    letI := sourceRetractLargerHomologyModule K P L n r
    Function.Surjective (sourceRetractHomologyRestrict K P L n r) := by
  letI := sourceRetractSmallerClassModule K P L n r
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerHomologyModule K P L n r
  letI := sourceRetractLargerHomologyModule K P L n r
  intro x
  exact ⟨sourceRetractHomologyExtend K P L n r x,
    sourceRetractHomologyRestrict_extend K P L n r x⟩

/-- **The original larger homology quotient is the smaller native homology group.**
For the actual restriction \(R_H\), its native quotient by \(\ker R_H\)
is linearly equivalent to the original smaller homology over \(A^{\mathrm{op}}\).
No preservation of arbitrary kernels by homology is asserted.

Source: derived here.
-/
def sourceRetractHomologyQuotientEquiv :
    letI := sourceRetractSmallerClassModule K P L n r
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerHomologyModule K P L n r
    letI := sourceRetractLargerHomologyModule K P L n r
    ((HomComplex P L).homology n ⧸ (sourceRetractHomologyRestrict K P L n r).ker) ≃ₗ[Aᵐᵒᵖ]
      (HomComplex K L).homology n := by
  letI := sourceRetractSmallerClassModule K P L n r
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerHomologyModule K P L n r
  letI := sourceRetractLargerHomologyModule K P L n r
  exact (sourceRetractHomologyRestrict K P L n r).quotKerEquivOfSurjective
    (sourceRetractHomologyRestrict_surjective K P L n r)

end CochainComplex.HomComplex

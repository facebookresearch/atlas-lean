/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.ClassLifting
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Cofiber classes with zero source

The cofiber sequence of the zero-source arrow 0 → B identifies its cofiber with B.
This is earned from the split short exact sequence and its zero last term. The
corresponding homology chart lets fixed-source cofiber class lifting recover an
ordinary functor Hom-image problem, which is useful for faithful nonfull examples.
The chart is constructed; no zero-source cofiber isomorphism is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace HomologicalComplex.CofiberCoefficients

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- The signed shift of the zero complex is a zero complex. -/
theorem isZero_shift_zero : IsZero (cofiberShift (0 : ChainComplex C ℤ)) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply HomologicalComplex.hom_ext
  intro i
  have hZero : 𝟙 (0 : ChainComplex C ℤ) = 0 :=
    (Limits.isZero_zero (ChainComplex C ℤ)).eq_of_src _ _
  have hComponent := congrArg
    (fun f : (0 : ChainComplex C ℤ) ⟶ (0 : ChainComplex C ℤ) => f.f (i - 1)) hZero
  change 𝟙 ((0 : ChainComplex C ℤ).X (i - 1)) = 0
  simpa only [HomologicalComplex.id_f, HomologicalComplex.zero_f] using hComponent

/-- The cofiber inclusion for a zero-source arrow is invertible by its short exact sequence. -/
theorem zeroSourceInr_isIso (B : ChainComplex C ℤ) :
    IsIso (cofiberInr (0 : (0 : ChainComplex C ℤ) ⟶ B)) :=
  ((cofiberSequence_shortExact (0 : (0 : ChainComplex C ℤ) ⟶ B)).isIso_f_iff).2
    isZero_shift_zero

/-- The zero-source cofiber is canonically isomorphic to its target complex. -/
def zeroSourceIso (B : ChainComplex C ℤ) :
    homotopyCofiber (0 : (0 : ChainComplex C ℤ) ⟶ B) ≅ B := by
  haveI := zeroSourceInr_isIso B
  exact (asIso (cofiberInr (0 : (0 : ChainComplex C ℤ) ⟶ B))).symm

/-- The zero-source chart inverse is the target inclusion. -/
@[simp]
theorem zeroSourceIso_inv (B : ChainComplex C ℤ) :
    (zeroSourceIso B).inv = cofiberInr (0 : (0 : ChainComplex C ℤ) ⟶ B) := by
  rfl

/-- Zero-source cofiber homology is the target homology through the constructed chart. -/
def zeroSourceHomologyIso (B : ChainComplex C ℤ) (i : ℤ) :
    (homotopyCofiber (0 : (0 : ChainComplex C ℤ) ⟶ B)).homology i ≅ B.homology i :=
  homologyMapIso (zeroSourceIso B) i

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (H : C ⥤ D) [H.Additive] (B : ChainComplex C ℤ) (i : ℤ)
  [H.PreservesLeftHomologyOf
    ((homotopyCofiber (0 : (0 : ChainComplex C ℤ) ⟶ B)).sc i)]

/-- The mapped zero-source cofiber homology is the coefficient image of the target homology. -/
def zeroSourceCoefficientHomologyIso :
    (homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map
      (0 : (0 : ChainComplex C ℤ) ⟶ B))).homology i ≅ H.obj (B.homology i) :=
  homologyCoefficientIso H (0 : (0 : ChainComplex C ℤ) ⟶ B) i ≪≫
    H.mapIso (zeroSourceHomologyIso B i)

/-- The coefficient homology chart factors through the original zero-source chart. -/
@[simp]
theorem zeroSourceCoefficientHomologyIso_hom :
    (zeroSourceCoefficientHomologyIso H B i).hom =
      (homologyCoefficientIso H (0 : (0 : ChainComplex C ℤ) ⟶ B) i).hom ≫
        H.map (zeroSourceHomologyIso B i).hom := by
  rfl

end HomologicalComplex.CofiberCoefficients

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Condensed.CompactFrobeniusUnit

/-!
# Tests for the compact Frobenius unit
-/

open CategoryTheory Opposite
open MathlibExt.DGSource
open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.Condensed
open LocalSolidCoefficientModels SolidTorsionFrobeniusModels SolidWeakPerfectModels
open FrobeniusCoefficientUnit
open WantedExt.AlgebraicGeometry.SolidFrobeniusComparison

variable (p : ℕ) [Fact p.Prime] (P : AffineUntilting p)
  (π : Pseudouniformizer p P) (h : π.element ∣ (p : P.pair.plus))
  (M : TorsionModel p P π) (F : FrobeniusModel p P π h M) (U : UnitInductionModel p P π M)

-- For the given induction model, a compact unit exists exactly when Frobenius is normalized.
example : Nonempty (CompactUnit p P π h M F U) ↔ IsGeometricallyNormalized p P π F :=
  ⟨fun ⟨a⟩ => a.source_normalization p P π h M F,
    fun hF => ⟨compactFrobeniusUnit p P π h M F hF U⟩⟩

-- The extension adjunction takes the linearization back to the Yoneda mate of the arrow.
example (hF : IsGeometricallyNormalized p P π F) :
    let a := compactFrobeniusUnit p P π h M F hF U
    ((F.extension.homIso (unitSource p P π M U) (unitRepresentable p P π M U)).hom.f 0)
      (a.linearization p P π h M F) =
      ((dgRepresentableHomIso (TorsionRing p P π) U.val.unit
        (F.restriction.functor.obj (unitRepresentable p P π M U)).toEnrichedFunctor).inv.f 0)
        (((F.restriction.value (unitRepresentable p P π M U) (op U.val.unit)).inv.f 0)
          a.arrow) := by
  have cancel {K L : CochainComplex (ModuleCat.{1} (TorsionRing p P π)) ℤ}
      (e : K ≅ L) (x : L.X 0) : e.hom.f 0 (e.inv.f 0 x) = x := by
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, Iso.inv_hom_id]
    rfl
  exact cancel (F.extension.homIso (unitSource p P π M U) (unitRepresentable p P π M U)) _

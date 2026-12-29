/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RelativeWittGeneralLinearLatticeQuotient
import MathlibExt.AlgebraicGeometry.NativeGeneralLinearPointRealization
import MathlibExt.AlgebraicGeometry.RelativeWittLatticeMatrixAction
import MathlibExt.AlgebraicGeometry.RelativeWittLatticeScalarExtension
import MathlibExt.AlgebraicGeometry.RelativeWittLoopLatticeCoordinates
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Tests for the Witt loop quotient

The inverse comparison recovers the sheafified quotient map on original loops. Residue tests
are $k$-algebras $R$ with $p = 0$ in $R$ and bijective $p$-power map, including the zero ring.
For the zero ring, the map to the empty product of principal localizations is faithfully flat.
-/

open CategoryTheory
open MathlibExt.AlgebraicGeometry RelativeWittLoopTests RelativeWittLatticeModels
open RelativeWittGeneralLinearOrbits RelativeWittIndRealizations
open NativeGeneralLinearSchemeCoordinates
open RelativeWittCoefficientDVRModels RelativeWittPrincipalCovers
open WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry (generalLinearLatticeQuotient)

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {B : Type} [CommRing B] [IsDomain B]
  [Algebra (WittVector p k) B] {pi : B} {n : ℕ} (D : ScalarExtension p k B pi n)
  (P : PointRealization B n) (A : MatrixAction p k B pi n D) (C : CoefficientData p k B pi)
  (O : OrbitCoordinates p k B pi n P D A)

example :
    let Q := generalLinearLatticeQuotient p k B pi n D P A C O
    (sheafification p k).map O.map ≫ Q.comparison.inv =
      (sheafification p k).map (quotientMap p k B pi n P) := by
  intro Q
  exact Q.comparison.comp_inv_eq.mpr Q.normalized.symm

example (R : PerfectAlgebra p k) [Subsingleton R.obj] :
    (RingHom.pi fun i : (∅ : Finset R.obj) ↦ (awayMap R i.val).hom.hom.toRingHom).FaithfullyFlat :=
  finite_cover R ∅ (Subsingleton.elim _ _)

open WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry

private abbrev W₂ := WittVector 2 (ZMod 2)

private noncomputable def binaryCoefficients : CoefficientData 2 (ZMod 2) W₂ 2 where
  perfect := PerfectRing.bijective_frobenius
  complete := WittVector.isAdicCompleteIdealSpanP (p := 2) (k := ZMod 2)
  uniformizer_nonzero := (WittVector.irreducible 2).ne_zero
  maximal := (WittVector.irreducible 2).maximalIdeal_eq
  residue := (Ideal.quotEquivOfEq (WittVector.irreducible 2).maximalIdeal_eq).trans
    WittVector.quotientPEquiv
  residue_normalized := by ext x; rfl
  ramification := 1
  ramification_positive := Nat.zero_lt_one
  ramification_ideal := (pow_one _).symm

-- For rank one over the Witt vectors of the binary field, use the actual orbit map.
example :
    let D := latticeScalarExtension 2 (ZMod 2) W₂ 2 1 binaryCoefficients
    let P := generalLinearPointRealization W₂ 1
    let A := latticeMatrixAction 2 (ZMod 2) W₂ 2 1 D binaryCoefficients
    let O := loopLatticeCoordinates 2 (ZMod 2) W₂ 2 1 D P A binaryCoefficients
    let Q := generalLinearLatticeQuotient 2 (ZMod 2) W₂ 2 1 D P A binaryCoefficients O
    (sheafification 2 (ZMod 2)).map (quotientMap 2 (ZMod 2) W₂ 2 1 P) ≫ Q.comparison.hom =
      (sheafification 2 (ZMod 2)).map O.map := by
  intro D P A O Q
  exact Q.normalized

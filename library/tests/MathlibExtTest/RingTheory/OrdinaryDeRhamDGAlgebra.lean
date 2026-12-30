/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.OrdinaryDeRhamDGAlgebra
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.Determinant

/-!
# The de Rham DG algebra of a polynomial plane

For `ℤ[X, Y]` over `ℤ`, the unit sends integers to constant polynomials, `dX ∧ dY` has
determinant coordinate `1`, and the graded Leibniz rule in bidegree `(1, 0)` subtracts
the term in which the differential acts on the second factor.
-/

noncomputable section

namespace MathlibExtTest.RingTheory.OrdinaryDeRhamDGAlgebra

open CategoryTheory MonoidalCategory KaehlerDifferential
open MathlibExt.RingTheory.OrdinaryDeRhamAlgebraModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open WantedExt.AlgebraicGeometry.OrdinaryDeRhamAlgebraModelsWanted

private abbrev P := MvPolynomial (Fin 2) ℤ
private abbrev alg := (ordinary_deRham_dg_algebra ℤ P).1
private abbrev model := (ordinary_deRham_dg_algebra ℤ P).2

private abbrev forms (p : ℕ) :=
  ((HomologicalComplex.Hom.isoApp model.complexIso (p : ℤ)) ≪≫ degreeIso ℤ P p).toLinearEquiv

-- The unit sends an actual scalar to the corresponding constant polynomial.
example (r : ℤ) : exteriorPower.zeroEquiv P Ω[P⁄ℤ]
    (forms 0 ((MonObj.one (X := alg.X)).f 0 (scalarUnit r))) = MvPolynomial.C r := by
  have h := model.unit (scalarUnit r)
  change forms 0 _ = _ at h
  rw [h, LinearEquiv.apply_symm_apply]
  exact congrArg (algebraMap ℤ P) ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (𝟙_ (ModuleCat ℤ))).toLinearEquiv.apply_symm_apply r)

private abbrev basis := mvPolynomialBasis ℤ (Fin 2)

private def dx (i : Fin 2) : alg.X.X 1 :=
  (forms 1).symm (exteriorPower.ιMulti P 1 fun _ ↦ D ℤ P (MvPolynomial.X i))

-- Computing the top exterior coordinate checks the actual product, including its orientation.
example : exteriorPower.alternatingMapLinearEquiv basis.det
    (forms 2 (multiplyHomogeneous alg (dx 0) (dx 1) rfl)) = 1 := by
  have h := model.product 1 1 (dx 0) (dx 1)
  change forms 2 _ = wedge ℤ P 1 1 (forms 1 _) (forms 1 _) at h
  rw [h]
  have hw : wedge ℤ P 1 1 (forms 1 (dx 0)) (forms 1 (dx 1)) =
      exteriorPower.ιMulti P 2 basis := by
    simp only [dx, LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    simp [wedge, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
      mvPolynomialBasis_apply, basis, Matrix.vecTail]
  rw [hw, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Module.Basis.det_self]

-- In bidegree (1,0), the tensor differential subtracts the term differentiating the scalar.
example (a : alg.X.X 1) (b : alg.X.X 0) :
    alg.X.d 1 2 (multiplyHomogeneous alg a b rfl) =
      multiplyHomogeneous alg (r := 2) (alg.X.d 1 2 a) b rfl -
        multiplyHomogeneous alg (r := 2) a (alg.X.d 0 1 b) rfl := by
  let μ := MonObj.mul (X := alg.X)
  have h := congrArg (HomologicalComplex.ιTensorObj alg.X alg.X 1 0 1 rfl ≫ ·) (μ.comm 1 2)
  rw [HomologicalComplex.ι_tensorObj_d'_assoc alg.X alg.X (p := 1) (q := 0) (j := 1)
    (p' := 2) (q' := 1) (j' := 2) rfl rfl rfl rfl, Preadditive.add_comp,
    Linear.units_smul_comp] at h
  have ht := ConcreteCategory.congr_hom h (a ⊗ₜ[ℤ] b)
  change alg.X.d 1 2 (multiplyHomogeneous alg (r := 1) a b rfl) =
    multiplyHomogeneous alg (r := 2) (alg.X.d 1 2 a) b rfl +
    (1 : ℤ).negOnePow • multiplyHomogeneous alg (r := 2) a (alg.X.d 0 1 b) rfl at ht
  simpa only [Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
    sub_eq_add_neg] using ht

end MathlibExtTest.RingTheory.OrdinaryDeRhamDGAlgebra

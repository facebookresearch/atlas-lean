/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RightDifferentialCoefficientModels

/-!
# Natural right differential operators on the coefficient sheaf

A natural family of finite-order operators acts on the coefficient sheaf of each
right differential module by its given right action on sections.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.RightHodgeSourceRequests

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.DifferentialOperatorSheaves
open MathlibExt.AlgebraicGeometry.DifferentialOperatorScalars
open MathlibExt.AlgebraicGeometry.RightDifferentialModules
open MathlibExt.AlgebraicGeometry.RightDifferentialCoefficientModels

variable {k : Type} [CommRing k] {M : Type} [TopologicalSpace M]
  {O : (Opens M)ᵒᵖ ⥤ CommAlgCat.{0} k}

private theorem commute_constant (P : NaturalOperator k M O) (a : k) :
    Commute (P.operator ⊤) (scalarFinite k M O ⊤ (algebraMap k (O.obj (op ⊤)) a)) := by
  change _ * _ = _ * _
  ext V x
  change (P.operator ⊤).val.val V
      ((O.map (homOfLE V.property).op).hom (algebraMap k (O.obj (op ⊤)) a) * x) =
    (O.map (homOfLE V.property).op).hom (algebraMap k (O.obj (op ⊤)) a) *
      (P.operator ⊤).val.val V x
  rw [AlgHom.commutes, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]

variable [HasSheafify (Opens.grothendieckTopology M) RingCat.{0}]

private theorem restrict_value (P : NaturalOperator k M O) {U V : (Opens M)ᵒᵖ} (f : U ⟶ V) :
    ((rightDifferentialRing k M O).obj.map f).hom
        (rightOperatorValue k M O U.unop (P.operator U.unop)) =
      rightOperatorValue k M O V.unop (P.operator V.unop) := by
  have h := (toSheafify (Opens.grothendieckTopology M) (rightOperatorPresheaf k M O)).naturality f
  rw [← P.restriction U.unop V.unop f.unop.le]
  exact congrArg (fun g ↦ g.hom (MulOpposite.op (P.operator U.unop))) h.symm

private theorem commute_coefficient (P : NaturalOperator k M O) (U : (Opens M)ᵒᵖ) (a : k) :
    Commute (rightOperatorValue k M O U.unop (P.operator U.unop))
      (((rightDifferentialRing k M O).obj.map ((fullOpenInitial M).to U)).hom
        (rightConstantScalar k M O a)) := by
  rw [← restrict_value P ((fullOpenInitial M).to U)]
  exact ((commute_constant P a).op.map
    ((toSheafify (Opens.grothendieckTopology M) (rightOperatorPresheaf k M O)).app (op ⊤)).hom).map
      ((rightDifferentialRing k M O).obj.map ((fullOpenInitial M).to U)).hom

/-- An actual natural finite-order right operator has its coefficient-linear sheaf realization. -/
def actual_right_coefficient_operator (k : Type) [CommRing k]
    (M : Type) [TopologicalSpace M] (O : (Opens M)ᵒᵖ ⥤ CommAlgCat.{0} k)
    [HasSheafify (Opens.grothendieckTopology M) RingCat.{0}]
    (P : NaturalOperator k M O) (N : RightModule k M O) : CoefficientOperator k M O P N where
  map.asHom.hom := {
    app := fun U ↦ ModuleCat.ofHom
      (X := ((rightCoefficients k M O).obj N).presheaf.obj U)
      (Y := ((rightCoefficients k M O).obj N).presheaf.obj U) {
        toFun := rightAct k M O N U.unop (P.operator U.unop)
        map_add' := fun (s t : N.val.obj U) ↦ smul_add _ s t
        map_smul' := fun a (s : N.val.obj U) ↦ by
          let r := ((rightDifferentialRing k M O).obj.map ((fullOpenInitial M).to U)).hom
            (rightConstantScalar k M O a)
          let p := rightOperatorValue k M O U.unop (P.operator U.unop)
          change p • (r • s) = r • (p • s)
          rw [← mul_smul, ← mul_smul, (commute_coefficient P U a).eq] }
    naturality := by
      intro U V f
      ext s
      symm
      exact (N.val.map_smul f _ s).trans (congrArg (· • N.val.map f s) (restrict_value P f)) }
  normalization _ _ := rfl

end WantedExt.AlgebraicGeometry.RightHodgeSourceRequests

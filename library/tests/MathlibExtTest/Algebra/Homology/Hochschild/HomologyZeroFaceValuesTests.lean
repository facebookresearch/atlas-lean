/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.HomologyZeroComparison
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Actual matrix faces, commutator boundaries and a surviving class

The integer matrix algebra acts on itself on the left and right. The genuine
coefficient bar supplies both low-degree coordinates. Its first boundary sends
E₁₀ ⊗ E₀₁ to E₁₁ − E₀₀, with the sign fixed by right action minus left action.

The coefficient quotient kills this nonzero boundary. Matrix trace descends
to the quotient because it kills commutators; the degree-zero comparison sends
the class of E₀₀ to a quotient class of trace one, which therefore survives.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped TensorProduct Simplicial

namespace HochschildFaceValueTests

private abbrev A := Matrix (Fin 2) (Fin 2) ℤ
private def E (i j : Fin 2) : A := Matrix.single i j 1
private abbrev U : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom ℤ)

private abbrev X : SimplicialObject (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.Hochschild.coefficientBar ℤ A A ⋙ U

private def e₀ : X _⦋0⦌ ≅ U.obj (ModuleCat.of ℤ A) :=
  U.mapIso
    (ModuleCat.Algebra.Hochschild.coefficientBarObjIso ℤ A A 0 ≪≫
      (ModuleCat.Algebra.Hochschild.zeroEquiv ℤ A A).toModuleIso)

private def e₁ : X _⦋1⦌ ≅ U.obj (ModuleCat.of ℤ (A ⊗[ℤ] A)) :=
  U.mapIso
    (ModuleCat.Algebra.Hochschild.coefficientBarObjIso ℤ A A 1 ≪≫
      (ModuleCat.Algebra.Hochschild.oneEquiv ℤ A A).toModuleIso)

private lemma right_formula (m a : A) :
    ModuleCat.Algebra.Hochschild.FaceValues.coordinateFace X e₀ e₁ 0
      (m ⊗ₜ[ℤ] a) = MulOpposite.op a • m := by
  change ModuleCat.Algebra.Hochschild.zeroEquiv ℤ A A
    ((ModuleCat.Algebra.Hochschild.face ℤ A A 0 0).hom
      ((ModuleCat.Algebra.Hochschild.oneEquiv ℤ A A).symm (m ⊗ₜ[ℤ] a))) = _
  rw [ModuleCat.Algebra.Hochschild.oneEquiv_symm_tmul,
    ModuleCat.Algebra.Hochschild.face_first_tprod,
    ModuleCat.Algebra.Hochschild.zeroEquiv_tprod]

private lemma left_formula (m a : A) :
    ModuleCat.Algebra.Hochschild.FaceValues.coordinateFace X e₀ e₁ 1
      (m ⊗ₜ[ℤ] a) = a • m := by
  change ModuleCat.Algebra.Hochschild.zeroEquiv ℤ A A
    ((ModuleCat.Algebra.Hochschild.face ℤ A A 0 (Fin.last 1)).hom
      ((ModuleCat.Algebra.Hochschild.oneEquiv ℤ A A).symm (m ⊗ₜ[ℤ] a))) = _
  rw [ModuleCat.Algebra.Hochschild.oneEquiv_symm_tmul,
    ModuleCat.Algebra.Hochschild.face_last_tprod,
    ModuleCat.Algebra.Hochschild.zeroEquiv_tprod]

private abbrev boundary : A ⊗[ℤ] A →ₗ[ℤ] A :=
  ModuleCat.Algebra.Hochschild.FaceValues.boundaryLinearMap
    X e₀ e₁ right_formula left_formula

private abbrev P : Submodule ℤ A :=
  ModuleCat.Algebra.Hochschild.commutatorSubmodule ℤ A A

private abbrev comparison :
    (AlternatingFaceMapComplex.obj X).homology 0 ≅ U.obj (ModuleCat.of ℤ (A ⧸ P)) :=
  ModuleCat.Algebra.Hochschild.FaceValues.homologyZeroIso
    X e₀ e₁ right_formula left_formula

private def classOf (m : A) : (AlternatingFaceMapComplex.obj X).homology 0 :=
  (AlternatingFaceMapComplex.homologyZeroClass X).hom (e₀.inv.hom m)

private lemma comparison_class (m : A) :
    comparison.hom.hom (classOf m) = P.mkQ m := by
  have h := ConcreteCategory.congr_hom
    (ModuleCat.Algebra.Hochschild.FaceValues.homologyZeroIso_class
      X e₀ e₁ right_formula left_formula) (e₀.inv.hom m)
  have he := ConcreteCategory.congr_hom e₀.inv_hom_id m
  change e₀.hom.hom (e₀.inv.hom m) = m at he
  change comparison.hom.hom (classOf m) = P.mkQ (e₀.hom.hom (e₀.inv.hom m)) at h
  rw [he] at h
  exact h

private def traceMap : A →ₗ[ℤ] ℤ := Matrix.traceLinearMap (Fin 2) ℤ ℤ

private lemma trace_kills : P ≤ LinearMap.ker traceMap := by
  change Submodule.span ℤ
    (Set.range (fun p : A × A => p.1 • p.2 - MulOpposite.op p.1 • p.2)) ≤
      LinearMap.ker traceMap
  apply Submodule.span_le.mpr
  rintro x ⟨⟨a, m⟩, rfl⟩
  change traceMap (a • m - MulOpposite.op a • m) = 0
  rw [map_sub]
  change Matrix.trace (a * m) - Matrix.trace (m * a) = 0
  exact sub_eq_zero.mpr (Matrix.trace_mul_comm a m)

private def quotientTrace : A ⧸ P →ₗ[ℤ] ℤ := P.liftQ traceMap trace_kills

private lemma signed_boundary :
    boundary (E 1 0 ⊗ₜ[ℤ] E 0 1) = E 1 1 - E 0 0 := by
  have hf : boundary (E 1 0 ⊗ₜ[ℤ] E 0 1) =
      MulOpposite.op (E 0 1) • E 1 0 - E 0 1 • E 1 0 :=
    ModuleCat.Algebra.Hochschild.FaceValues.boundaryLinearMap_tmul
      (k := ℤ) (A := A) (M := A) X e₀ e₁ right_formula left_formula (E 1 0) (E 0 1)
  rw [hf]
  change E 1 0 * E 0 1 - E 0 1 * E 1 0 = E 1 1 - E 0 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [E, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]

private lemma surviving_trace :
    quotientTrace (comparison.hom.hom (classOf (E 0 0))) = 1 := by
  rw [comparison_class]
  change Matrix.trace (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)) = 1
  exact Matrix.trace_single_eq_same
    (n := Fin 2) (α := ℤ) (i := (0 : Fin 2)) (c := (1 : ℤ))

example : boundary (E 1 0 ⊗ₜ[ℤ] E 0 1) = E 1 1 - E 0 0 := signed_boundary

example : boundary (E 1 0 ⊗ₜ[ℤ] E 0 1) ≠ 0 := by
  rw [signed_boundary]
  intro h
  have hd := congrArg (fun m : A => m 1 1) h
  norm_num [E, Matrix.single] at hd

example : quotientTrace (comparison.hom.hom (classOf (E 0 0))) = 1 := surviving_trace

example : classOf (E 0 0) ≠ 0 := by
  intro h
  have ht := congrArg (fun x => quotientTrace (comparison.hom.hom x)) h
  rw [surviving_trace, map_zero] at ht
  have hzero : quotientTrace (0 : A ⧸ P) = 0 := quotientTrace.map_zero
  exact (by decide : (1 : ℤ) ≠ 0) (ht.trans hzero)

example : classOf (boundary (E 1 0 ⊗ₜ[ℤ] E 0 1)) = 0 := by
  apply comparison.toLinearEquiv.injective
  change comparison.hom.hom (classOf (boundary (E 1 0 ⊗ₜ[ℤ] E 0 1))) =
    comparison.hom.hom 0
  rw [comparison_class, map_zero]
  have hmem : boundary (E 1 0 ⊗ₜ[ℤ] E 0 1) ∈ P := by
    have hrange : LinearMap.range boundary = P :=
      ModuleCat.Algebra.Hochschild.FaceValues.range_boundaryLinearMap
        (k := ℤ) (A := A) (M := A) X e₀ e₁ right_formula left_formula
    exact hrange.le ⟨E 1 0 ⊗ₜ[ℤ] E 0 1, rfl⟩
  change (Submodule.Quotient.mk (boundary (E 1 0 ⊗ₜ[ℤ] E 0 1)) : A ⧸ P) = 0
  simpa only [Submodule.Quotient.mk_eq_zero] using hmem

example : (MulOpposite.op (algebraMap ℤ A 2) • E 0 1) 0 1 = 2 := by
  rw [ModuleCat.Algebra.Hochschild.FaceValues.rightGroundSmul
    X e₀ e₁ right_formula 2 (E 0 1)]
  norm_num [E, Matrix.single]

end HochschildFaceValueTests

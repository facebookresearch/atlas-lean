/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.RelativeTensorBarWords
import Mathlib.Algebra.Module.Opposite
import Mathlib.LinearAlgebra.Matrix.Notation
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.NormNum

/-!
# The interior relative-bar face on noncommuting integer matrices

The two matrix units r=E₀₁ and s=E₁₀ satisfy rs=E₀₀ and sr=E₁₁. A raw degree-two barPure
point uses unit right and left coefficients with the ordered word(r,s). The actual interior
face is decoded by matrix multiplication to rs, and its(0,0) entry is1. Reversing the word
reads0. The detector is an independent ground-linear map on degree-one bar terms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open ModuleCat.RelativeTensorBar
open scoped TensorProduct Matrix

namespace MathlibExtTest.RelativeTensorBarNoncommuting

private abbrev R := Matrix (Fin 2) (Fin 2) ℤ
private abbrev M : ModuleCat.{0} Rᵐᵒᵖ := ModuleCat.of Rᵐᵒᵖ R
private abbrev N : ModuleCat.{0} R := ModuleCat.of R R
private abbrev Y := rightUnderlying ℤ R M
private abbrev X := leftUnderlying ℤ R N
private abbrev RK := ringUnderlying ℤ R

private def r : R := !![0, 1; 0, 0]
private def s : R := !![0, 0; 1, 0]

private lemma rs_value : (r * s) 0 0 = 1 := by
  simp [r, s, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sr_value : (s * r) 0 0 = 0 := by
  simp [r, s, Matrix.mul_apply, Fin.sum_univ_two]

private lemma noncommuting : r * s ≠ s * r := by
  intro h
  have hv := congrArg (fun a : R => a 0 0) h
  rw [rs_value, sr_value] at hv
  norm_num at hv

/-- An independently defined bilinear product of the regular right and left coefficients. -/
private def coefficientProduct : Y ⊗ X ⟶ RK :=
  ModuleCat.MonoidalCategory.tensorLift (M₁ := Y) (M₂ := X) (M₃ := RK)
    (fun m n => LinearMap.mul ℤ R m n)
    (by
      intro m m' n
      let f : R →ₗ[ℤ] R := (LinearMap.mul ℤ R).flip n
      exact f.map_add m m')
    (by
      intro c m n
      let p : R := m
      let f : R →ₗ[ℤ] R := (LinearMap.mul ℤ R).flip n
      change f (Y.isModule.smul c m) = RK.isModule.smul c (f p)
      exact Eq.trans (congrArg (fun z : R => f z) (int_smul_eq_zsmul Y.isModule c m))
        (Eq.trans (f.toAddMonoidHom.map_zsmul c p)
          (int_smul_eq_zsmul RK.isModule c (f p)).symm))
    (by
      intro m n n'
      exact (LinearMap.mul ℤ R m).map_add n n')
    (by
      intro c m n
      let q : R := n
      let f : R →ₗ[ℤ] R := LinearMap.mul ℤ R m
      change f (X.isModule.smul c n) = RK.isModule.smul c (f q)
      exact Eq.trans (congrArg (fun z : R => f z) (int_smul_eq_zsmul X.isModule c n))
        (Eq.trans (f.toAddMonoidHom.map_zsmul c q)
          (int_smul_eq_zsmul RK.isModule c (f q)).symm))

private lemma coefficientProduct_tmul (m n : R) :
    coefficientProduct.hom ((show Y from m) ⊗ₜ[ℤ] (show X from n)) = m * n := by
  change LinearMap.mul ℤ R m n = m * n
  exact LinearMap.mul_apply' m n

private abbrev B := literalBar ℤ R M N

/-- Multiply all three degree-one factors, without using any face comparison inverse. -/
private def detector : B.obj (Opposite.op (SimplexCategory.mk 1)) ⟶ RK :=
  (α_ Y RK X).inv ≫ (rightAction ℤ R M ▷ X) ≫ coefficientProduct

private lemma detector_barPure (q : R) :
    detector.hom (barPure ℤ R M N 1 (1 : R) ![q] (1 : R)) = q := by
  let m : Y := (1 : R)
  let n : X := (1 : R)
  let q₀ : RK := q
  let action := rightAction ℤ R M
  let reassociated : ModuleCat.{0} ℤ := (Y ⊗ RK) ⊗ X
  let coefficients : ModuleCat.{0} ℤ := Y ⊗ X
  let inner : ModuleCat.{0} ℤ := RK ⊗ X
  let input : B.obj (Opposite.op (SimplexCategory.mk 1)) :=
    m ⊗ₜ[ℤ] (q₀ ⊗ₜ[ℤ] n)
  have hpower : powerPure ℤ R 1 X ![q] n = q₀ ⊗ₜ[ℤ] n :=
    powerPure_one ℤ R X ![q] n
  have hinput : barPure ℤ R M N 1 (1 : R) ![q] (1 : R) = input :=
    Eq.trans (barPure_val ℤ R M N 1 (1 : R) ![q] (1 : R))
      (congrArg (fun z : inner => m ⊗ₜ[ℤ] z) hpower)
  have hcomp : detector.hom input =
      coefficientProduct.hom ((action ▷ X).hom ((α_ Y RK X).inv.hom input)) := rfl
  refine Eq.trans (congrArg detector.hom hinput) (Eq.trans hcomp ?_)
  refine Eq.trans (congrArg (fun z : reassociated =>
    coefficientProduct.hom ((action ▷ X).hom z))
      (ModuleCat.MonoidalCategory.associator_inv_apply (M := Y) (N := RK) (K := X) m q₀ n)) ?_
  refine Eq.trans (congrArg (fun z : coefficients => coefficientProduct.hom z)
    (ModuleCat.MonoidalCategory.whiskerRight_apply action X (m ⊗ₜ[ℤ] q₀) n)) ?_
  have haction : action.hom (m ⊗ₜ[ℤ] q₀) = (show Y from (1 : R) * q) :=
    rightAction_tmul ℤ R M (1 : R) q
  refine Eq.trans (congrArg (fun z : Y => coefficientProduct.hom (z ⊗ₜ[ℤ] n)) haction) ?_
  exact Eq.trans (coefficientProduct_tmul ((1 : R) * q) 1) ((mul_one _).trans (one_mul q))

private def inputWord : B.obj (Opposite.op (SimplexCategory.mk 2)) :=
  barPure ℤ R M N 2 (1 : R) ![r, s] (1 : R)

private def outputWord : B.obj (Opposite.op (SimplexCategory.mk 1)) :=
  (B.map (SimplexCategory.δ (1 : Fin 3)).op).hom inputWord

private lemma outputWord_eq :
    outputWord = barPure ℤ R M N 1 (1 : R) ![r * s] (1 : R) := by
  dsimp only [outputWord, inputWord]
  rw [barPure_d_one]
  congr 1
  funext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  rfl

example : r * s ≠ s * r := noncommuting

example : detector.hom outputWord = r * s := by
  rw [outputWord_eq, detector_barPure]

example : (detector.hom outputWord) 0 0 = 1 := by
  rw [outputWord_eq, detector_barPure, rs_value]

example : outputWord ≠ barPure ℤ R M N 1 (1 : R) ![s * r] (1 : R) := by
  intro h
  have hv := congrArg detector.hom h
  rw [outputWord_eq, detector_barPure, detector_barPure] at hv
  exact noncommuting hv

example : (detector.hom (barPure ℤ R M N 1 (1 : R) ![s * r] (1 : R))) 0 0 = 0 := by
  rw [detector_barPure, sr_value]

example : outputWord ≠ 0 := by
  intro h
  have hv : (detector.hom outputWord) 0 0 = 1 := by
    rw [outputWord_eq, detector_barPure, rs_value]
  have hz : detector.hom outputWord = (0 : RK) :=
    Eq.trans (congrArg detector.hom h) (map_zero detector.hom)
  have hentry : (detector.hom outputWord) 0 0 = (0 : ℤ) :=
    congrArg (fun a : RK => (a : R) (0 : Fin 2) (0 : Fin 2)) hz
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (Eq.trans hentry.symm hv)

example : barPure ℤ R M N 0 (1 : R) (fun i => Fin.elim0 i) (1 : R) =
    (show Y from (1 : R)) ⊗ₜ[ℤ] (show X from (1 : R)) := by
  rw [barPure_val, powerPure_zero]

end MathlibExtTest.RelativeTensorBarNoncommuting

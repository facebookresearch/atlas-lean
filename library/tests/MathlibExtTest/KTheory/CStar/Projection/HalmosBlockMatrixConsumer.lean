/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.KTheory.CStar.Projection.HalmosPath
import MathlibExt.KTheory.CStar.Projection.BlockMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Nonreal finite partial isometries, rectangular conjugation and block arithmetic. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped CStarAlgebra

namespace HalmosBlockMatrixConsumer

open CStarKTheory

local instance coefficientOrder : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
local instance coefficientOrderedRing : StarOrderedRing ℂ :=
  CStarAlgebra.spectralOrderedRing ℂ

private abbrev Mat (n : ℕ) := CStarMatrix (Fin n) (Fin n) ℂ

@[local simp] private lemma literal_apply {m n : ℕ} {A : Type*}
    (T : Fin m → Fin n → A) (i : Fin m) (j : Fin n) :
    CStarMatrix.ofMatrix T i j = T i j := rfl

private def «partial» : Mat 2 := CStarMatrix.ofMatrix ![![0, Complex.I], ![0, 0]]
private def sourceProjection : Mat 2 := CStarMatrix.ofMatrix ![![0, 0], ![0, 1]]
private def rangeProjection : Mat 2 := CStarMatrix.ofMatrix ![![1, 0], ![0, 0]]

private theorem sourceProjection_star : IsStarProjection sourceProjection := by
  apply isStarProjection_iff'.mpr
  constructor
  · apply CStarMatrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sourceProjection, CStarMatrix.mul_apply, Fin.sum_univ_succ]
  · apply CStarMatrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sourceProjection, CStarMatrix.star_apply]

private theorem rangeProjection_star : IsStarProjection rangeProjection := by
  apply isStarProjection_iff'.mpr
  constructor
  · apply CStarMatrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rangeProjection, CStarMatrix.mul_apply, Fin.sum_univ_succ]
  · apply CStarMatrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rangeProjection, CStarMatrix.star_apply]

private theorem partial_source : star «partial» * «partial» = sourceProjection := by
  apply CStarMatrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [«partial», sourceProjection, CStarMatrix.mul_apply, CStarMatrix.star_apply,
      Fin.sum_univ_succ]

private theorem partial_range : «partial» * star «partial» = rangeProjection := by
  apply CStarMatrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [«partial», rangeProjection, CStarMatrix.mul_apply, CStarMatrix.star_apply,
      Fin.sum_univ_succ]

private theorem partial_triple : «partial» * star «partial» * «partial» = «partial» := by
  rw [partial_range]
  apply CStarMatrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [«partial», rangeProjection, CStarMatrix.mul_apply, Fin.sum_univ_succ]

example : star «partial» ≠ «partial» := by
  intro h
  have he := congrArg (fun M : Mat 2 => M 0 1) h
  norm_num [«partial», CStarMatrix.star_apply] at he
  exact Complex.I_ne_zero he.symm

private def halmos : Mat 4 := halmosUnitary «partial» sourceProjection rangeProjection

example : halmos ∈ unitary (Mat 4) :=
  halmosUnitary_mem_unitary sourceProjection_star rangeProjection_star
    partial_source partial_range partial_triple

example : halmos 0 1 = Complex.I ∧ halmos 3 2 = -Complex.I := by
  constructor
  · exact blockMatrix_castAdd_castAdd «partial» (1 - rangeProjection)
      (1 - sourceProjection) (star «partial») (0 : Fin 2) (1 : Fin 2)
  · change blockMatrix «partial» (1 - rangeProjection) (1 - sourceProjection) (star «partial»)
      (Fin.natAdd 2 (1 : Fin 2)) (Fin.natAdd 2 (0 : Fin 2)) = -Complex.I
    rw [blockMatrix_natAdd_natAdd, CStarMatrix.star_apply] <;> norm_num [«partial»]

example : halmos * blockDiagonal (1 : Mat 2) (0 : Mat 2) * star halmos =
    CStarMatrix.ofMatrix ![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0]] := by
  change halmosUnitary «partial» sourceProjection rangeProjection *
      blockDiagonal (1 : Mat 2) (0 : Mat 2) *
      star (halmosUnitary «partial» sourceProjection rangeProjection) = _
  rw [halmosUnitary_conj_diag sourceProjection_star rangeProjection_star
    partial_source partial_range partial_triple]
  apply CStarMatrix.ext
  intro i j
  have hc : (1 : Mat 2) - sourceProjection = rangeProjection := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      norm_num [sourceProjection, rangeProjection, CStarMatrix.sub_apply, CStarMatrix.one_apply]
  rw [hc]
  fin_cases i <;> fin_cases j <;> rfl

private def lineProjection : MatrixProjection ℂ where
  size := 1
  matrix := 1
  isProjection := isStarProjection_iff'.mpr ⟨by simp, by simp⟩

private def column : CStarMatrix (Fin 2) (Fin 1) ℂ :=
  CStarMatrix.ofMatrix ![![(3 : ℂ) / 5], ![4 * Complex.I / 5]]

private theorem column_isometry : CStarMatrix.conjTranspose column * column = 1 := by
  apply CStarMatrix.ext
  intro i j
  fin_cases i
  fin_cases j
  norm_num [column, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
    CStarMatrix.one_apply, Fin.sum_univ_succ, map_ofNat]
  <;> ring_nf <;> norm_num [Complex.I_sq]

private def transported := MatrixProjection.starIsometryConj lineProjection column column_isometry

example : transported.size = 2 ∧ transported.matrix =
    CStarMatrix.ofMatrix ![![(9 : ℂ) / 25, -12 * Complex.I / 25],
      ![12 * Complex.I / 25, (16 : ℂ) / 25]] := by
  constructor
  · rfl
  · change column * (1 : Mat 1) * CStarMatrix.conjTranspose column = _
    apply CStarMatrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [column,
        CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, CStarMatrix.one_apply,
        Fin.sum_univ_succ, map_ofNat] <;> ring_nf <;> norm_num [Complex.I_sq]

private def pBlock : CStarMatrix (Fin 1) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix ![![1, Complex.I]]
private def qBlock : Mat 1 := CStarMatrix.ofMatrix ![![2]]
private def rBlock : Mat 2 := CStarMatrix.ofMatrix ![![3, 4], ![5, 6]]
private def sBlock : CStarMatrix (Fin 2) (Fin 1) ℂ := CStarMatrix.ofMatrix ![![7], ![8]]
private def rectangularBlocks : Mat 3 := blockMatrix pBlock qBlock rBlock sBlock

example : rectangularBlocks 0 1 = Complex.I ∧ rectangularBlocks 0 2 = 2 ∧
    rectangularBlocks 1 0 = 3 ∧ rectangularBlocks 2 2 = 8 :=
  ⟨blockMatrix_castAdd_castAdd pBlock qBlock rBlock sBlock (0 : Fin 1) (1 : Fin 2),
    blockMatrix_castAdd_natAdd pBlock qBlock rBlock sBlock (0 : Fin 1) (0 : Fin 1),
    blockMatrix_natAdd_castAdd pBlock qBlock rBlock sBlock (0 : Fin 2) (0 : Fin 2),
    blockMatrix_natAdd_natAdd pBlock qBlock rBlock sBlock (1 : Fin 2) (0 : Fin 1)⟩

example : CStarMatrix.conjTranspose rectangularBlocks 1 0 = -Complex.I := by
  change CStarMatrix.conjTranspose (blockMatrix pBlock qBlock rBlock sBlock)
      (Fin.castAdd 1 (1 : Fin 2)) (Fin.castAdd 2 (0 : Fin 1)) = -Complex.I
  rw [blockMatrix_conjTranspose, blockMatrix_castAdd_castAdd,
    CStarMatrix.conjTranspose_apply] <;> norm_num [pBlock]

example : (rectangularBlocks * CStarMatrix.conjTranspose rectangularBlocks) 0 0 = 6 := by
  change (blockMatrix pBlock qBlock rBlock sBlock *
      CStarMatrix.conjTranspose (blockMatrix pBlock qBlock rBlock sBlock))
      (Fin.castAdd 2 (0 : Fin 1)) (Fin.castAdd 2 (0 : Fin 1)) = 6
  rw [blockMatrix_conjTranspose, blockMatrix_mul, blockMatrix_castAdd_castAdd]
  norm_num [pBlock, qBlock, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
    Fin.sum_univ_succ]

private def survivor : CStarMatrix (Fin 1) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix ![![Complex.I, 2]]

example : blockMatrix (0 : CStarMatrix (Fin 0) (Fin 0) ℂ)
      (0 : CStarMatrix (Fin 0) (Fin 2) ℂ)
      (0 : CStarMatrix (Fin 1) (Fin 0) ℂ) survivor = survivor ∧ survivor 0 0 = Complex.I := by
  constructor
  · apply CStarMatrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · rfl

private abbrev UMat (n : ℕ) := CStarMatrix (Fin n) (Fin n) (Unitization ℂ ℂ)
private def unitizedProjection : UMat 1 :=
  CStarMatrix.ofMatrix ![![Unitization.inr (1 : ℂ)]]
private def unitizedPartial : UMat 1 :=
  CStarMatrix.ofMatrix ![![Unitization.inr Complex.I]]

private theorem unitizedProjection_star : IsStarProjection unitizedProjection := by
  apply isStarProjection_iff'.mpr
  constructor
  · apply CStarMatrix.ext
    intro i j
    fin_cases i
    fin_cases j
    apply Unitization.ext <;>
      norm_num [unitizedProjection, CStarMatrix.mul_apply, Fin.sum_univ_succ]
  · apply CStarMatrix.ext
    intro i j
    fin_cases i
    fin_cases j
    apply Unitization.ext <;> norm_num [unitizedProjection, CStarMatrix.star_apply]

private theorem unitized_source : star unitizedPartial * unitizedPartial = unitizedProjection := by
  apply CStarMatrix.ext
  intro i j
  fin_cases i
  fin_cases j
  apply Unitization.ext <;>
    norm_num [unitizedPartial, unitizedProjection, CStarMatrix.mul_apply,
      CStarMatrix.star_apply, Fin.sum_univ_succ]

private theorem unitized_range : unitizedPartial * star unitizedPartial = unitizedProjection := by
  apply CStarMatrix.ext
  intro i j
  fin_cases i
  fin_cases j
  apply Unitization.ext <;>
    norm_num [unitizedPartial, unitizedProjection, CStarMatrix.mul_apply,
      CStarMatrix.star_apply, Fin.sum_univ_succ]

example : ∃ P : ℝ → UMat 4, (∀ θ, IsStarProjection (P θ)) ∧
    (∀ i j, Continuous (fun θ => (P θ i j).snd)) ∧
    (P (Real.pi / 2) 0 0).fst = 1 ∧ (P (Real.pi / 2) 0 0).snd = 0 := by
  obtain ⟨P, hP, hscalar, hcont, hend, _, _⟩ :=
    exists_whiteheadPath unitizedProjection_star unitizedProjection_star
      unitized_source unitized_range
  refine ⟨P, hP, hcont, ?_, ?_⟩
  · rw [hscalar]
    change blockDiagonal (blockDiagonal (1 : Mat 1) (0 : Mat 1)) (0 : Mat 2)
        (Fin.castAdd 2 (Fin.castAdd 1 (0 : Fin 1)))
        (Fin.castAdd 2 (Fin.castAdd 1 (0 : Fin 1))) = 1
    rw [blockDiagonal_castAdd_castAdd, blockDiagonal_castAdd_castAdd] <;> rfl
  · have h := congrArg (fun M : UMat 4 => (M 0 0).snd) hend
    change (P (Real.pi / 2) 0 0).snd = 0 at h
    exact h

end HalmosBlockMatrixConsumer

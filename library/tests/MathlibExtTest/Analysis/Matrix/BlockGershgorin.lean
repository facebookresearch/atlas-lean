/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.BlockGershgorin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Finset Set
open scoped Matrix.Norms.L2Operator

private abbrev J (b : Bool) := Fin (if b then 1 else 2)
private instance (b : Bool) : Nonempty (J b) := by cases b <;> exact ⟨0⟩
private abbrev M := Matrix (Sigma J) (Sigma J) ℂ
private abbrev block (A : M) (i j : Bool) := A.submatrix (Sigma.mk i) (Sigma.mk j)

-- A scalar diagonal block gives a disk even if the other block has a different dimension.
private lemma disk (A : M) (i : Bool) (c : ℂ) (hd : block A i i = c • 1)
    (row : (∑ j ∈ Finset.univ.erase i, ‖block A i j‖) ≤ 1) {z : ℂ}
    (hz : z ∈ A.blockGershgorinRegion i) : ‖z - c‖ ≤ 1 := by
  by_cases eq : z = c
  · simp [eq]
  let d := z - c
  have dn : d ≠ 0 := sub_ne_zero.mpr eq
  have unit : (d • (1 : Matrix (J i) (J i) ℂ)) * (d⁻¹ • 1) = 1 := by
    simp [smul_smul, dn]
  have inv := Matrix.inv_eq_right_inv unit
  have one : ‖(1 : Matrix (J i) (J i) ℂ)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]; simp
  change z ∈ spectrum ℂ (block A i i) ∨ 1 ≤ ‖(z • 1 - block A i i)⁻¹‖ * _ at hz
  rw [hd] at hz; rcases hz with hs | hb
  · exact False.elim (hs (by
      change IsUnit (algebraMap ℂ _ z - c • 1)
      rw [Algebra.algebraMap_eq_smul_one, ← sub_smul, isUnit_iff_isUnit_det]
      exact isUnit_of_mul_isUnit_left (show IsUnit ((d • (1 : Matrix (J i) (J i) ℂ)).det *
        (d⁻¹ • (1 : Matrix (J i) (J i) ℂ)).det) by
          rw [← det_mul, unit, det_one]; exact isUnit_one)))
  · rw [← sub_smul, inv, norm_smul, one, mul_one, norm_inv] at hb
    change ‖d‖ ≤ 1
    have bound := hb.trans (mul_le_mul_of_nonneg_left row (inv_nonneg.mpr (norm_nonneg d)))
    rw [mul_one, le_inv_comm₀ one_pos (norm_pos_iff.mpr dn), inv_one] at bound
    exact bound

-- For a 2+1 partition centred at 0 and 10, arbitrary rectangular couplings of norm ≤ 1
-- need not vanish in either direction. There are exactly two roots in the first region,
-- not one per selected block. The count is algebraic, including possible repeated roots.
open scoped Classical in
example (A : M) (h₀ : block A false false = 0) (h₁ : block A true true = (10 : ℂ) • 1)
    (r : ∀ i, (∑ j ∈ Finset.univ.erase i, ‖block A i j‖) ≤ 1) :
    (spectrum ℂ A ⊆ A.blockGershgorinRegion false ∪ A.blockGershgorinRegion true) ∧
      (A.charpoly.roots.filter (· ∈ A.blockGershgorinRegion false)).card = 2 := by
  classical
  have left {z} (hz : z ∈ A.blockGershgorinRegion false) : ‖z‖ ≤ 1 := by
    simpa using disk A false 0 (by simpa using h₀) (r _) hz
  have right {z} (hz : z ∈ A.blockGershgorinRegion true) : ‖z - 10‖ ≤ 1 :=
    disk A true 10 h₁ (r _) hz
  have sep : Disjoint (A.blockGershgorinRegion false) (A.blockGershgorinRegion true) := by
    apply Set.disjoint_left.mpr; intro z l u
    have triangle := norm_sub_le z (z - 10)
    rw [sub_sub_cancel, Complex.norm_ofNat] at triangle; linarith [left l, right u]
  constructor
  · intro z hz; obtain ⟨i, hi⟩ := mem_iUnion.mp (A.spectrum_subset_iUnion_blockGershgorinRegion hz)
    cases i <;> simp_all
  · have comp : ({false} : Finset Bool)ᶜ = {true} := by decide
    simpa [comp, J] using A.card_roots_blockGershgorinRegion {false} (by simpa [comp] using sep)

-- A defective block with zero coupling has a one-point region. It still contributes its
-- full size, even though it has only one eigenvector direction.
private def jordanBlocks : (b : Bool) → Matrix (J b) (J b) ℂ
  | false => !![0, 1; 0, 0]
  | true => 1

example :
    let A := blockDiagonal' jordanBlocks
    A.blockGershgorinRegion false = {0} ∧ (A.charpoly.roots.filter (· = 0)).card = 2 := by
  intro A
  have region (i : Bool) : A.blockGershgorinRegion i = spectrum ℂ (jordanBlocks i) := by
    have diag : block A i i = jordanBlocks i := ext fun x y ↦ blockDiagonal'_apply_eq _ i x y
    have off (j) (h : j ≠ i) : block A i j = 0 := by
      ext x y; exact blockDiagonal'_apply_ne jordanBlocks x y h.symm
    have row : (∑ j ∈ Finset.univ.erase i, ‖block A i j‖) = 0 :=
      sum_eq_zero fun j hj ↦ by rw [off j (mem_erase.mp hj).1, norm_zero]
    ext z; change (z ∈ spectrum ℂ (block A i i) ∨ 1 ≤ ‖(z • 1 - block A i i)⁻¹‖ * _) ↔ _
    rw [row, diag]; simp
  have r0 : A.blockGershgorinRegion false = {0} := by
    rw [region]; ext z; rw [mem_spectrum_iff_not_isUnit_eval_charpoly, eval_charpoly]
    change ¬IsUnit (Matrix.scalar (Fin 2) z - !![0, 1; 0, 0]).det ↔ z = 0
    simp [det_fin_two, scalar_apply]
  have r1 : A.blockGershgorinRegion true = {1} := by rw [region]; simp [jordanBlocks]
  have comp : ({false} : Finset Bool)ᶜ = {true} := by decide
  have sep : Disjoint (A.blockGershgorinRegion false) (A.blockGershgorinRegion true) := by
    simp [r0, r1]
  refine ⟨r0, ?_⟩
  simpa [comp, r0, J] using A.card_roots_blockGershgorinRegion {false} (by simpa [comp] using sep)

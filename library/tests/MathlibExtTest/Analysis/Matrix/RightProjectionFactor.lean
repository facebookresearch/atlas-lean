/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.RightProjectionFactor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Rectangular right projection factors: multiple, unique, and absent

The unused third coordinate creates two solutions for one pair of rows. Removing it makes
the two range bounds coincide. An oblique idempotent is also tested: it is a right factor
for a different pair of rows, although no orthogonal projection can be one.
-/

open Matrix WithLp
namespace Matrix.RightProjectionFactor.Examples

private abbrev Row (n : ℕ) := Matrix (Fin 1) (Fin n) ℂ
private def a : Row 3 := !![1, 0, 0]
private def b : Row 3 := !![1, 1, 0]
private def p : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, 0, 0]
private def q : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, 0, 1]

private lemma factors : (IsStarProjection p ∧ a = b * p) ∧ (IsStarProjection q ∧ a = b * q) := by
  constructor <;> constructor
  · apply isStarProjection_iff'.mpr; constructor
    · rw [p, diagonal_mul_diagonal]; congr 1; funext j; fin_cases j <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [p, star_eq_conjTranspose,
        conjTranspose_apply, diagonal]
  · ext i j; fin_cases i; fin_cases j <;> norm_num [a, b, p, Matrix.mul_diagonal]
  · apply isStarProjection_iff'.mpr; constructor
    · rw [q, diagonal_mul_diagonal]; congr 1; funext j; fin_cases j <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [q, star_eq_conjTranspose,
        conjTranspose_apply, diagonal]
  · ext i j; fin_cases i; fin_cases j <;> norm_num [a, b, q, Matrix.mul_diagonal]

example : a * aᴴ = b * aᴴ ∧ aᴴ.toEuclideanLin.range < (b - a).toEuclideanLin.ker ∧
    ¬(∃! r : Matrix (Fin 3) (Fin 3) ℂ, IsStarProjection r ∧ a = b * r) := by
  have ne : p ≠ q := by
    intro h; have e := congrArg (fun D ↦ D (2 : Fin 3) (2 : Fin 3)) h
    norm_num [p, q] at e
  have nu : ¬(∃! r : Matrix (Fin 3) (Fin 3) ℂ, IsStarProjection r ∧ a = b * r) := by
    rintro ⟨r, _, unique⟩; exact ne ((unique p factors.1).trans (unique q factors.2).symm)
  obtain ⟨exists_iff, classify, _⟩ := criterion_and_ranges a b
  have bounds := (classify p factors.1.1).mp factors.1.2
  exact ⟨exists_iff.mp ⟨p, factors.1⟩, lt_of_le_of_ne (bounds.1.trans bounds.2)
    (fun e ↦ nu ((existsUnique_iff a b).mpr e)), nu⟩

private def a₂ : Row 2 := !![1, 0]
private def b₂ : Row 2 := !![1, 1]

private lemma coincident : a₂ᴴ.toEuclideanLin.range = (b₂ - a₂).toEuclideanLin.ker := by
  apply le_antisymm
  · rw [LinearMap.range_le_ker_iff, ← toLpLin_mul_same]
    have zero : (b₂ - a₂) * a₂ᴴ = 0 := by
      ext i j; rw [Matrix.mul_apply]; fin_cases i; fin_cases j
      norm_num [a₂, b₂, Fin.sum_univ_two, conjTranspose_apply]
    rw [zero, map_zero]
  · intro v hv
    have h : ((b₂ - a₂) *ᵥ v.ofLp) 0 = 0 := congrArg (fun w : EuclideanSpace ℂ (Fin 1) ↦ w 0) hv
    have h₁ : v.ofLp 1 = 0 := by simpa [b₂, a₂, mulVec, dotProduct, Fin.sum_univ_two] using h
    refine ⟨toLp 2 (fun _ : Fin 1 ↦ v.ofLp 0), ?_⟩
    ext j; fin_cases j <;> simp [a₂, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
      conjTranspose_apply, h₁]

example : ∃! r : Matrix (Fin 2) (Fin 2) ℂ, IsStarProjection r ∧ a₂ = b₂ * r :=
  (existsUnique_iff a₂ b₂).mpr coincident

private noncomputable def c : Row 2 := !![1, Complex.I]
private noncomputable def oblique : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 0]

private lemma no_orthogonal_factor : ¬∃ r : Matrix (Fin 2) (Fin 2) ℂ,
    IsStarProjection r ∧ c = a₂ * r := by
  intro h
  have e := congrArg (fun D : Matrix (Fin 1) (Fin 1) ℂ ↦ D 0 0) ((criterion_and_ranges c a₂).1.mp h)
  norm_num [c, a₂, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] at e

example : c = a₂ * oblique ∧ oblique * oblique = oblique ∧ ¬IsStarProjection oblique ∧
    ¬∃ r : Matrix (Fin 2) (Fin 2) ℂ, IsStarProjection r ∧ c = a₂ * r := by
  have e : c = a₂ * oblique := by
    ext i j; fin_cases i; fin_cases j <;> norm_num [c, a₂, oblique, mul_apply, Fin.sum_univ_two]
  refine ⟨e, ?_, fun h ↦ no_orthogonal_factor ⟨oblique, h, e⟩, no_orthogonal_factor⟩
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [oblique, mul_apply, Fin.sum_univ_two]

end Matrix.RightProjectionFactor.Examples

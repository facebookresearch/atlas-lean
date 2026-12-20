/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.WalshPerronSpectratope
import Mathlib.Tactic

noncomputable section
namespace WalshPerronTest
open Matrix Matrix.WalshPerron Finset
open scoped Matrix BigOperators

private lemma oneBit : walsh 1 = !![1, 1; 1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [walsh, Fin.prod_univ_succ, BitVec.getLsbD]

private lemma twoBits : walsh 2 = !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [walsh, Fin.prod_univ_succ, BitVec.getLsbD] <;> decide

-- A single spectral value in dimension one: the normalized slice consists of (1).
example (v : Fin 1 → ℝ) : v ∈ convexHull ℝ (Set.range (walsh 0)) ↔ v 0 = 1 := by
  rw [← normalized_iff_mem_convexHull]; constructor
  · exact And.right
  · intro eq; refine ⟨?_, eq⟩; intro i j; fin_cases i; fin_cases j
    rw [diagonalization_apply]; norm_num [walsh, mulVec, dotProduct, eq]
    change 0 ≤ ∑ j : Fin 1, v j; simp [eq]

private abbrev mid : Fin 2 → ℝ := ![1, 0]
private abbrev out : Fin 2 → ℝ := ![1, 2]

private lemma midpoint : walsh 1 * diagonal mid * (walsh 1)⁻¹ = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
  ext i j; rw [diagonalization_apply, oneBit]
  change ((2 : ℝ) ^ 1)⁻¹ * (∑ t : Fin 2, _ * mid t) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [mid, mulVec, dotProduct, Fin.sum_univ_two, BitVec.ofFin]

example : (∀ i j, 0 ≤ (walsh 1 * diagonal mid * (walsh 1)⁻¹) i j) ∧
    mid ∈ convexHull ℝ (Set.range (walsh 1)) := by
  have h (i j : Fin 2) : 0 ≤ (walsh 1 * diagonal mid * (walsh 1)⁻¹) i j := by
    rw [midpoint]; fin_cases i <;> fin_cases j <;> norm_num
  exact ⟨h, (normalized_iff_mem_convexHull (n := 1) mid).mp ⟨h, rfl⟩⟩

example : out ∉ convexHull ℝ (Set.range (walsh 1)) := by
  intro e; have bad := ((normalized_iff_mem_convexHull (n := 1) out).mpr e).1 0 1
  rw [diagonalization_apply, oneBit] at bad
  change 0 ≤ ((2 : ℝ) ^ 1)⁻¹ * (∑ t : Fin 2, _ * out t) at bad
  norm_num [mulVec, dotProduct, out, Fin.sum_univ_two, BitVec.ofFin] at bad

-- All four barycentric coordinates of the interior point are positive: 1/4, 1/4, 3/8, 1/8.
private abbrev inside : Fin 4 → ℝ := ![1, 1 / 4, 0, -(1 / 4)]
private abbrev outside : Fin 4 → ℝ := ![1, -1, -1, -1]

private lemma insideWeights (i : Fin 4) :
    ((2 : ℝ) ^ 2)⁻¹ * (walsh 2 *ᵥ inside) i = (![1 / 4, 1 / 4, 3 / 8, 1 / 8] : Fin 4 → ℝ) i := by
  rw [twoBits]; change ((2 : ℝ) ^ 2)⁻¹ * (∑ j : Fin 4, _ * inside j) = _
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, inside]

example : inside ∈ convexHull ℝ (Set.range (walsh 2)) ∧
    outside ∉ convexHull ℝ (Set.range (walsh 2)) := by
  constructor
  · apply (normalized_iff_mem_convexHull (n := 2) inside).mp; refine ⟨?_, rfl⟩; intro i j
    rw [diagonalization_apply, insideWeights]
    generalize (BitVec.ofFin i ^^^ BitVec.ofFin j).toFin = k
    fin_cases k <;> norm_num
  · intro e; have h := ((normalized_iff_mem_convexHull (n := 2) outside).mpr e).1 0 0
    rw [diagonalization_apply, twoBits] at h
    change 0 ≤ ((2 : ℝ) ^ 2)⁻¹ * (∑ t : Fin 4, _ * outside t) at h
    norm_num [mulVec, dotProduct, Fin.sum_univ_succ, outside, BitVec.ofFin] at h

end WalshPerronTest
end

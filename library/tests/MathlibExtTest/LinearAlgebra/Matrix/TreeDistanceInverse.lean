/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.TreeDistanceInverse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # Concrete checks for the Graham–Lovász distance matrix inverse -/

namespace TreeInverseExamples

open SimpleGraph Matrix

private noncomputable abbrev D {V : Type*} (G : SimpleGraph V) : Matrix V V ℚ :=
  Matrix.of fun i j ↦ (G.dist i j : ℚ)

private abbrev tau {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : ℚ :=
  2 - (G.degree i : ℚ)

private def candidate {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : V → ℚ) : Matrix V V ℚ :=
  (-(1 / 2) : ℚ) • G.lapMatrix ℚ +
    (2 * ((Fintype.card V : ℚ) - 1))⁻¹ • vecMulVec t t

private abbrev star := starGraph (0 : Fin 4)

private def distances : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 1, 1, 1; 1, 0, 2, 2; 1, 2, 0, 2; 1, 2, 2, 0]

private def inverse : Matrix (Fin 4) (Fin 4) ℚ :=
  !![-4 / 3, 1 / 3, 1 / 3, 1 / 3;
      1 / 3, -1 / 3, 1 / 6, 1 / 6;
      1 / 3, 1 / 6, -1 / 3, 1 / 6;
      1 / 3, 1 / 6, 1 / 6, -1 / 3]

-- A pair of distinct leaves has a common neighbor (the center), but no edge.
private lemma star_dist {V : Type*} [DecidableEq V] (r i j : V) :
    (starGraph r).dist i j = (if i = j then 0 else if i = r ∨ j = r then 1 else 2) := by
  split_ifs with hij hc
  · subst j; exact SimpleGraph.dist_self
  · exact dist_eq_one_iff_adj.mpr (starGraph_adj.mpr ⟨hij, hc⟩)
  · rw [SimpleGraph.dist, edist_eq_two_iff.mpr ⟨hij, by simp [hc], r, by
      simp [mem_commonNeighbors, not_or.mp hc]⟩]
    rfl

private lemma star_distances : D star = distances := by
  funext i j
  change ((starGraph 0).dist i j : ℚ) = distances i j
  rw [star_dist]
  fin_cases i <;> fin_cases j <;> decide

example : tau star = ![-1, 1, 1, 1] := by decide +kernel

-- Literal multiplication is independent of the graph formula.
private lemma literal_mul : distances * inverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, distances, inverse, Fin.sum_univ_four, Matrix.one_apply]

private lemma star_candidate : candidate star (tau star) = inverse := by decide +kernel

example : (D star)⁻¹ = candidate star (tau star) := by
  rw [star_distances, star_candidate]
  exact Matrix.inv_eq_right_inv literal_mul

-- Dropping the correction misses a nonzero off-diagonal leaf entry.
example : ((-(1 / 2) : ℚ) • star.lapMatrix ℚ) 1 2 = 0 ∧ inverse 1 2 = 1 / 6 := by decide +kernel

-- Subtracting in ℕ before casting makes the center weight zero and changes its diagonal.
example : 2 - star.degree 0 = (0 : ℕ) ∧
    candidate star (fun i ↦ ((2 - star.degree i : ℕ) : ℚ)) 0 0 = -3 / 2 ∧
    inverse 0 0 = -4 / 3 := by decide +kernel

private abbrev edge := starGraph (0 : Fin 2)
private def swap : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]

example : tau edge = ![1, 1] := by decide +kernel

example : (D edge)⁻¹ = D edge ∧ candidate edge (tau edge) = D edge := by
  have h : D edge = swap := by
    funext i j
    change ((starGraph 0).dist i j : ℚ) = swap i j
    rw [star_dist]
    fin_cases i <;> fin_cases j <;> decide
  rw [h]
  exact ⟨Matrix.inv_eq_right_inv (by decide +kernel : swap * swap = 1), by decide +kernel⟩

-- The general theorem supplies nonsingularity as well as the inverse on this tree.
example : IsUnit (D star) ∧ (D star)⁻¹ = inverse := by
  obtain ⟨hu, hi⟩ := (isTree_starGraph (0 : Fin 4)).inv_distMatrix (by decide)
  exact ⟨hu, hi.trans star_candidate⟩

end TreeInverseExamples

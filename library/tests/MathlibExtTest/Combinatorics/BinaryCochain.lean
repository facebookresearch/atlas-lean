/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BinaryCochain

/-!
# Tests of augmented binary cochains
-/

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MathlibExt.Combinatorics.BinaryCochain

namespace BinaryCochainTest

private def simplex := ({3, 7} : Finset ℕ).powerset
private def edge : facesOfCard simplex 2 := ⟨{3, 7}, by decide⟩
private def left : facesOfCard simplex 1 := ⟨{3}, by decide⟩
private def right : facesOfCard simplex 1 := ⟨{7}, by decide⟩

-- Augmentation gives the constant one function at both vertices.
example : (1 : BinaryCochain simplex 1) ∈ coboundaries simplex 0 := by
  refine ⟨1, ?_⟩
  funext v
  have hv : v = left ∨ v = right := by revert v; decide
  have h : (Finset.univ : Finset (facesOfCard simplex 0)) = {⟨∅, by decide⟩} := by decide
  simp only [coboundary, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, h,
    Finset.sum_singleton, Matrix.map_apply, Matrix.transpose_apply]
  rcases hv with rfl | rfl <;> simp [boundaryMatrix, left, right]

-- The two opposite signs both contribute one modulo two.
private theorem onEdge (f : BinaryCochain simplex 1) :
    coboundary simplex 1 f edge = f left + f right := by
  have h : (Finset.univ : Finset (facesOfCard simplex 1)) = {left, right} := by decide
  simp only [coboundary, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, h,
    Finset.sum_pair (by decide : left ≠ right), Matrix.map_apply, Matrix.transpose_apply]
  have erase : ({3, 7} : Finset ℕ).erase 7 = {3} := by decide
  have hl : boundaryMatrix simplex 1 left edge ≠ 0 := by
    simp [boundaryMatrix, left, edge, Finset.sum_pair (by decide : (3 : ℕ) ≠ 7), erase]
  have hr : boundaryMatrix simplex 1 right edge ≠ 0 := by
    simp [boundaryMatrix, right, edge, Finset.sum_pair (by decide : (3 : ℕ) ≠ 7), erase]
  simp [hl, hr]

example : coboundary simplex 1 1 edge = 0 := by
  rw [onEdge]
  decide

example : (1 : BinaryCochain simplex 2) ∈ cocycles simplex 1 := by
  apply LinearMap.mem_ker.mpr
  funext σ
  exact False.elim ((by decide : ∀ s : facesOfCard simplex 3, False) σ)

example {K : Finset (Finset ℕ)} {d i : ℕ} (X : PureWeightedComplex K d) (hi : i ≤ d) :
    weightedNorm X hi 1 = 1 := by
  simpa [weightedNorm] using X.sum_faceLaw_toReal (Nat.succ_le_succ hi)

end BinaryCochainTest

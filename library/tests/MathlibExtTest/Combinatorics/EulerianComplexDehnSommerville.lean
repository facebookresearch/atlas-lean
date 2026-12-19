/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.EulerianComplexDehnSommerville

open Finset Polynomial
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MathlibExt.Combinatorics.EulerianComplex

namespace MathlibExtTest.Combinatorics.EulerianComplexDehnSommerville

/-- The boundary of a triangle: a circle with three vertices and three edges. -/
private def triangleBoundary : Finset (Finset ℕ) :=
  {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}}

private lemma triangleBoundary_isSimplicialComplex : IsSimplicialComplex triangleBoundary := by
  unfold IsSimplicialComplex
  decide

private lemma triangleBoundary_isEulerian : IsEulerian triangleBoundary 2 := by
  refine ⟨fun F hF => ?_, by decide⟩
  have h : ∀ F ∈ triangleBoundary, IsFacet triangleBoundary F → F.card = 2 := by
    unfold IsFacet
    decide
  exact h F hF.1 hF

-- The h-vector of the triangle boundary is `(1, 1, 1)`.
example : hVector triangleBoundary 2 0 = 1 ∧ hVector triangleBoundary 2 1 = 1 ∧
    hVector triangleBoundary 2 2 = 1 := by
  decide

example (j : ℕ) (hj : j ≤ 2) :
    hVector triangleBoundary 2 j = hVector triangleBoundary 2 (2 - j) :=
  hVector_eq_hVector_sub triangleBoundary_isSimplicialComplex triangleBoundary_isEulerian hj

-- Equation (3.73) for the triangle boundary, where `W = (1, 3, 3)`.
example : ∑ i ∈ range 3, C ((facesOfCard triangleBoundary i).card : ℤ) * (X - 1) ^ i =
    ∑ i ∈ range 3, C ((-1) ^ (2 - i) * ((facesOfCard triangleBoundary i).card : ℤ)) * X ^ i :=
  sum_card_facesOfCard_mul_X_sub_one_pow triangleBoundary_isSimplicialComplex
    triangleBoundary_isEulerian

/-- Two points: the zero-dimensional sphere. -/
private def twoPoints : Finset (Finset ℕ) := {∅, {0}, {1}}

private lemma twoPoints_isEulerian : IsEulerian twoPoints 1 := by
  refine ⟨fun F hF => ?_, by decide⟩
  have h : ∀ F ∈ twoPoints, IsFacet twoPoints F → F.card = 1 := by
    unfold IsFacet
    decide
  exact h F hF.1 hF

example : hVector twoPoints 1 0 = hVector twoPoints 1 1 :=
  hVector_eq_hVector_sub (by unfold IsSimplicialComplex; decide) twoPoints_isEulerian
    (by norm_num)

/-- A single edge with its two vertices: a ball, not a sphere. -/
private def edge : Finset (Finset ℕ) := {∅, {0}, {1}, {0, 1}}

-- Its h-vector `(1, 0, 0)` is not symmetric, so the edge is not Eulerian of rank 3.
example : ¬ IsEulerian edge 2 := by
  intro hE
  have h := hVector_eq_hVector_sub (by unfold IsSimplicialComplex; decide) hE (j := 0)
    (Nat.zero_le 2)
  revert h
  decide

end MathlibExtTest.Combinatorics.EulerianComplexDehnSommerville

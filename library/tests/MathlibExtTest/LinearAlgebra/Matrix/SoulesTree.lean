/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SoulesTree
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace SoulesTreeTest
open Matrix Matrix.Soules Finset
open scoped BigOperators Matrix

-- The first two leaves form one child of the root. The child norms are 5 and 12;
-- their parent has norm 13. The internal labels are 25 at the root and q at the fork.
private abbrev child (q : ℝ) : BinaryTree ℝ := .node q .nil .nil

private abbrev tree (q : ℝ) : BinaryTree ℝ := .node 25 (child q) .nil

private def weights (q : ℝ) : Leaf (tree q) → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ 3) (fun _ ↦ 4)) (fun _ ↦ 12)

private def rows (q : ℝ) : Fin 3 → Leaf (tree q) :=
  ![.inl (.inl ()), .inl (.inr ()), .inr ()]

private def cols (q : ℝ) : Fin 3 → Option (Fork (tree q)) :=
  ![none, some none, some (some (.inl none))]

private lemma pos (q) (i : Leaf (tree q)) : 0 < weights q i := by
  rcases i with (i | j) | k <;> norm_num [weights]

-- Exact entries of all three columns, in principal/root/child order.
private lemma explicitBasis : (basisMatrix (tree 0) (weights 0)).submatrix (rows 0) (cols 0) =
    !![3 / 13, 36 / 65, 4 / 5; 4 / 13, 48 / 65, -(3 / 5); 12 / 13, -(5 / 13), 0] := by
  let x := weights 0
  let y : Leaf (child 0) → ℝ := x ∘ Sum.inl
  let c := weightNorm (T := tree 0) x
  let a := weightNorm (T := child 0) y
  let b := weightNorm (T := .nil) (x ∘ Sum.inr)
  let u := weightNorm (T := .nil) (y ∘ Sum.inl)
  let w := weightNorm (T := .nil) (y ∘ Sum.inr)
  have norms : c = 13 ∧ a = 5 ∧ b = 12 ∧ u = 3 ∧ w = 4 := by
    norm_num [c, a, b, u, w, y, x, tree, child, weights, weightNorm, Fintype.sum_sum_type,
      leafFintype, Function.comp_def]
  obtain ⟨hc, ha, hb, hu, hw⟩ := norms
  ext i j; fin_cases i <;> fin_cases j
  · change a / c * (u / a * 1) = (3 / 13 : ℝ); norm_num [ha, hc, hu]
  · change b / c * (u / a * 1) = (36 / 65 : ℝ); norm_num [ha, hb, hc, hu]
  · change w / a * 1 = (4 / 5 : ℝ); norm_num [ha, hw]
  · change a / c * (w / a * 1) = (4 / 13 : ℝ); norm_num [ha, hc, hw]
  · change b / c * (w / a * 1) = (48 / 65 : ℝ); norm_num [ha, hb, hc, hw]
  · change -(u / a) * 1 = -(3 / 5 : ℝ); norm_num [ha, hu]
  · change b / c * 1 = (12 / 13 : ℝ); norm_num [hb, hc]
  · change -(a / c) * 1 = -(5 / 13 : ℝ); norm_num [ha, hc]
  · rfl

private noncomputable abbrev M (q : ℝ) :=
  basisMatrix (tree q) (weights q) * diagonal (eigenvalues (tree q) 194) *
    (basisMatrix (tree q) (weights q))ᵀ

-- Check the same entries by multiplying the three explicit matrices, without the ancestor formula.
example : let R := (basisMatrix (tree 0) (weights 0)).submatrix (rows 0) (cols 0)
    R * diagonal ![(194 : ℝ), 25, 0] * Rᵀ = !![18, 24, 36; 24, 32, 48; 36, 48, 169] := by
  dsimp only; rw [explicitBasis]; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, vecMul_diagonal]

-- The leaves of weights 3 and 4 meet at the inner fork, the other pairs at the root.
-- On the diagonal the right-hand leaf receives the additional increment 25/144.
example : (M 0).submatrix (rows 0) (rows 0) = !![18, 24, 36; 24, 32, 48; 36, 48, 169] := by
  ext i j; change M 0 (rows 0 i) (rows 0 j) = _
  rw [show M 0 (rows 0 i) (rows 0 j) = _ from entry_eq (tree 0) (weights 0) (pos 0) 194 _ _]
  fin_cases i <;> fin_cases j <;>
    norm_num [rows, tree, child, weights, ancestor, nodeValue, weightNorm, Fintype.sum_sum_type,
      leafFintype, Function.comp_def]

example (i j : Leaf (tree 0)) (ne : i ≠ j) : 0 < M 0 i j := by
  apply offDiagonal_pos (weights 0) (pos 0) (by norm_num : (25 : ℝ) < 194) _ _ i j ne
  · norm_num [child, OrderedBelow]
  · trivial

-- Only the child label changes, from 0 to 50. The principal eigenvalue is still largest,
-- but the inner fork now exceeds its parent and the off-diagonal entry is exactly zero.
example : ¬ OrderedBelow (child 50) 25 ∧ M 50 (rows 50 0) (rows 50 1) = 0 := by
  constructor
  · norm_num [OrderedBelow, child]
  · rw [show M 50 (rows 50 0) (rows 50 1) = _ from
      entry_eq (tree 50) (weights 50) (pos 50) 194 _ _]
    norm_num [rows, tree, child, weights, ancestor, nodeValue, weightNorm, Fintype.sum_sum_type,
      leafFintype, Function.comp_def]

end SoulesTreeTest

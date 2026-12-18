/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.MultipartiteSpanningTrees
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic

open SimpleGraph Finset Matrix
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted

-- Both hosts have nine vertices and 24 edges in three parts, but their tree counts differ.
private abbrev sizesA : Fin 3 → ℕ := ![1, 4, 4]
private abbrev sizesB : Fin 3 → ℕ := ![2, 2, 5]
private abbrev host (s : Fin 3 → ℕ) := completeMultipartiteGraph fun i => Fin (s i)

private lemma edge_counts : (host sizesA).edgeFinset.card = 24 ∧
    (host sizesB).edgeFinset.card = 24 := by
  have a := (host sizesA).sum_degrees_eq_twice_card_edges
  have b := (host sizesB).sum_degrees_eq_twice_card_edges
  have sa : ∑ x, (host sizesA).degree x = 48 := by decide +kernel
  have sb : ∑ x, (host sizesB).degree x = 48 := by decide +kernel
  omega

example : (host sizesA).edgeFinset.card = (host sizesB).edgeFinset.card ∧
    numSpanningTrees (host sizesA) = 140625 ∧ numSpanningTrees (host sizesB) = 112896 := by
  have allA (i : Fin 3) : Nonempty (Fin (sizesA i)) :=
    ⟨⟨0, (by decide : ∀ j, 0 < sizesA j) i⟩⟩
  have allB (i : Fin 3) : Nonempty (Fin (sizesB i)) :=
    ⟨⟨0, (by decide : ∀ j, 0 < sizesB j) i⟩⟩
  refine ⟨edge_counts.1.trans edge_counts.2.symm, ?_, ?_⟩
  · rw [numSpanningTrees_completeMultipartiteGraph (by decide : 0 < 3)]
    simp only [Fintype.card_fin]; decide +kernel
  · rw [numSpanningTrees_completeMultipartiteGraph (by decide : 0 < 3)]
    simp only [Fintype.card_fin]; decide +kernel

-- The positive part-size assumption permits a single part. Its host is edgeless.
example : numSpanningTrees (completeMultipartiteGraph fun _ : Fin 1 => Fin 3) = 0 ∧
    numSpanningTrees (completeMultipartiteGraph fun _ : Fin 1 => Fin 1) = 1 := by
  constructor <;> rw [numSpanningTrees_completeMultipartiteGraph (by decide : 0 < 1)] <;>
    simp

-- Distinct signed update vectors: u is −1 on the left and v is 1 on the right. The
-- perturbation is nonsymmetric, and the determinant need not be a nonnegative tree count.
open Classical in
example : let G := completeBipartiteGraph (Fin 2) (Fin 3)
    let u : Fin 2 ⊕ Fin 3 → ℤ := Sum.elim (fun _ => -1) (fun _ => 0)
    let v : Fin 2 ⊕ Fin 3 → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)
    (G.lapMatrix ℤ + vecMulVec u v).det = -72 := by
  classical
  dsimp only
  rw [det_lapMatrix_add_vecMulVec, numSpanningTrees_completeBipartiteGraph]
  simp [Fintype.sum_sum_type]

-- K₂,₃ has twelve spanning trees, but in characteristic five the all-ones Laplacian update
-- is singular. The rank-one identity does not require dividing by the number of vertices.
open Classical in
example : let G := completeBipartiteGraph (Fin 2) (Fin 3)
    numSpanningTrees G = 12 ∧
    (G.lapMatrix (ZMod 5) + vecMulVec (1 : Fin 2 ⊕ Fin 3 → ZMod 5) 1).det = 0 := by
  classical
  dsimp only
  have trees : numSpanningTrees (completeBipartiteGraph (Fin 2) (Fin 3)) = 12 := by
    rw [numSpanningTrees_completeBipartiteGraph]; decide
  refine ⟨trees, ?_⟩
  rw [det_lapMatrix_add_vecMulVec, trees]; simp; decide

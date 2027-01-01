/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.CorankTwoWalkStructure
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for corank-two walk matrices

Swapping the two internal vertices of a four-vertex path preserves its labelled walk
matrix. Swapping an endpoint with an internal vertex preserves the degree multiset but
changes the labelled walk matrix. A signed star with an isolated vertex tests the matrix
factorization independently of the graph theorem.
-/

private noncomputable abbrev SimpleGraph.allOnesWalkMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ((G.adjMatrix ℝ ^ j.val).mulVec (fun _ ↦ 1)) i

namespace CW.Examples

open Matrix SimpleGraph

private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev G := pathGraph 4
private abbrev H := G.comap (Equiv.swap 1 2)

private instance : DecidableRel G.Adj := fun _ _ ↦ decidable_of_iff' _ pathGraph_adj

private lemma H_ne_G : H ≠ G := by
  intro h
  have hg : G.Adj 0 1 := by decide
  have hh : ¬ H.Adj 0 1 := by decide
  exact hh (h ▸ hg)

private lemma adjMatrix_G : G.adjMatrix ℝ = !![0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma adjMatrix_H : H.adjMatrix ℝ = !![0, 0, 1, 0; 0, 0, 1, 1; 1, 1, 0, 0; 0, 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def commonWalk : Mat := !![1, 1, 2, 3; 1, 2, 3, 5; 1, 2, 3, 5; 1, 1, 2, 3]

private def counts (a b : ℝ) : Fin 4 → ℝ := ![a, b, b, a]

-- Counts constant on the two endpoints and on the two internal vertices stay so at each step.
private lemma walk_of_counts (P : SimpleGraph (Fin 4)) [DecidableRel P.Adj]
    (h : ∀ a b, P.adjMatrix ℝ *ᵥ counts a b = counts b (a + b)) :
    P.allOnesWalkMatrix = commonWalk := by
  let w (k : ℕ) := (P.adjMatrix ℝ ^ k) *ᵥ (fun _ ↦ 1)
  have h0 : w 0 = counts 1 1 := by
    simp only [w, pow_zero, one_mulVec]
    funext i
    fin_cases i <;> rfl
  have step (k : ℕ) : w (k + 1) = P.adjMatrix ℝ *ᵥ w k := by
    simp only [w, pow_succ', mulVec_mulVec]
  have h1 : w 1 = counts 1 2 := by rw [step 0, h0, h]; norm_num
  have h2 : w 2 = counts 2 3 := by rw [step 1, h1, h]; norm_num
  have h3 : w 3 = counts 3 5 := by rw [step 2, h2, h]; norm_num
  ext i j
  fin_cases j
  · change w 0 i = commonWalk i 0
    rw [h0]
    fin_cases i <;> rfl
  · change w 1 i = commonWalk i 1
    rw [h1]
    fin_cases i <;> rfl
  · change w 2 i = commonWalk i 2
    rw [h2]
    fin_cases i <;> rfl
  · change w 3 i = commonWalk i 3
    rw [h3]
    fin_cases i <;> rfl

private lemma walk_G : G.allOnesWalkMatrix = commonWalk := by
  apply walk_of_counts
  intro a b
  rw [adjMatrix_G]
  funext i
  fin_cases i <;> simp [counts, mulVec, dotProduct, Fin.sum_univ_succ, add_comm]

private lemma walk_H : H.allOnesWalkMatrix = commonWalk := by
  apply walk_of_counts
  intro a b
  rw [adjMatrix_H]
  funext i
  fin_cases i <;> simp [counts, mulVec, dotProduct, Fin.sum_univ_succ, add_comm]

-- There are only two row types; the top-left minor has determinant one.
private lemma rank_commonWalk : commonWalk.rank = 2 := by
  apply le_antisymm
  · let B : Matrix (Fin 2) (Fin 4) ℝ := !![1, 1, 2, 3; 1, 2, 3, 5]
    let rowType : Fin 4 → Fin 2 := ![0, 1, 1, 0]
    have he : commonWalk = B.submatrix rowType id := by
      ext i j
      fin_cases i <;> rfl
    rw [he]
    exact (rank_submatrix_le B rowType id).trans B.rank_le_height
  · let pick : Fin 2 → Fin 4 := ![0, 1]
    have hd : (commonWalk.submatrix pick pick).det ≠ 0 := by
      rw [det_fin_two]
      change (1 * 2 - 1 * 1 : ℝ) ≠ 0
      norm_num
    simpa [rank_of_det_ne_zero hd] using rank_submatrix_le commonWalk pick pick

-- Exercise the public theorem, including the orientation of its two subspace equalities.
example :
    let W := G.allOnesWalkMatrix
    let D := G.adjMatrix ℝ - H.adjMatrix ℝ
    D.rank = 2 ∧ LinearMap.ker D.mulVecLin = LinearMap.range W.mulVecLin ∧
      LinearMap.range D.mulVecLin = LinearMap.ker Wᵀ.mulVecLin ∧
      ∃ u v : Fin 4 → ℝ, u ≠ 0 ∧ v ≠ 0 ∧ Disjoint (Function.support u) (Function.support v) ∧
        (∀ i, (u i = 0 ∨ u i = 1 ∨ u i = -1) ∧ (v i = 0 ∨ v i = 1 ∨ v i = -1)) ∧
        D = vecMulVec u v + vecMulVec v u ∧ LinearIndependent ℝ ![u, v] ∧
        Submodule.span ℝ ({u, v} : Set (Fin 4 → ℝ)) = LinearMap.ker Wᵀ.mulVecLin := by
  apply CorankTwoWalk.adjacency_difference G H H_ne_G.symm (walk_G.trans walk_H.symm)
  change G.allOnesWalkMatrix.rank + 2 = 4
  rw [walk_G, rank_commonWalk]

private def u : Fin 4 → ℝ := ![1, 0, 0, -1]
private def v : Fin 4 → ℝ := ![0, 1, -1, 0]

-- Entry (0,1) is +1 and (0,2) is -1; reversing the difference would reverse both signs.
example : G.adjMatrix ℝ - H.adjMatrix ℝ = vecMulVec u v + vecMulVec v u := by
  rw [adjMatrix_G, adjMatrix_H]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [u, v, vecMulVec_apply]

example : G.allOnesWalkMatrixᵀ *ᵥ u = 0 ∧ G.allOnesWalkMatrixᵀ *ᵥ v = 0 := by
  rw [walk_G]
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [commonWalk, u, v, mulVec, dotProduct, Fin.sum_univ_succ]

-- Dropping the transpose is not valid: the first row pairs with u to give 1 - 3.
example : (G.allOnesWalkMatrix *ᵥ u) 0 = -2 := by
  rw [walk_G]
  norm_num [commonWalk, u, mulVec, dotProduct, Fin.sum_univ_succ]

private abbrev relabelled := G.comap (Equiv.swap 0 1)
private def relabelledIso : relabelled ≃g G := SimpleGraph.Iso.comap (Equiv.swap 0 1) G

example : Finset.univ.val.map (fun i ↦ relabelled.degree i) =
    Finset.univ.val.map (fun i ↦ G.degree i) := by
  have h : (fun i ↦ relabelled.degree i) = (fun i ↦ G.degree i) ∘ relabelledIso.toEquiv :=
    funext fun i ↦ (relabelledIso.degree_eq i).symm
  rw [h, ← Multiset.map_map, Multiset.map_univ_val_equiv]

private lemma relabelled_zero_one : relabelled.allOnesWalkMatrix 0 1 = 2 := by
  change ((relabelled.adjMatrix ℝ ^ 1) *ᵥ (fun _ ↦ 1)) 0 = 2
  rw [pow_one]
  simp only [mulVec, dotProduct, Fin.sum_univ_succ]
  change (0 * 1 + (1 * 1 + (1 * 1 + (0 * 1 + 0))) : ℝ) = 2
  norm_num

example : relabelled.allOnesWalkMatrix ≠ G.allOnesWalkMatrix := by
  intro h
  have he := congrArg (fun M : Mat ↦ M 0 1) (h.trans walk_G)
  change relabelled.allOnesWalkMatrix 0 1 = 1 at he
  rw [relabelled_zero_one] at he
  norm_num at he

-- A matrix input with a negative edge and a positive edge, and an entirely zero fourth row.
private def signedStar : Mat := !![0, -1, 1, 0; -1, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0]

private lemma rank_signedStar : signedStar.rank = 2 := by
  apply le_antisymm
  · let X : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, -1; 0, 1; 0, 0]
    let Y : Matrix (Fin 2) (Fin 4) ℝ := !![0, -1, 1, 0; 1, 0, 0, 0]
    have he : signedStar = X * Y := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [signedStar, X, Y, mul_apply, Fin.sum_univ_succ]
    rw [he]
    exact (rank_mul_le_left X Y).trans X.rank_le_width
  · let pick : Fin 2 → Fin 4 := ![0, 1]
    have hd : (signedStar.submatrix pick pick).det ≠ 0 := by
      rw [det_fin_two]
      change (0 * 0 - (-1) * (-1) : ℝ) ≠ 0
      norm_num
    simpa [rank_of_det_ne_zero hd] using rank_submatrix_le signedStar pick pick

example : ∃ x y : Fin 4 → ℝ, x ≠ 0 ∧ y ≠ 0 ∧ Disjoint (Function.support x) (Function.support y) ∧
    (∀ i, (x i = 0 ∨ x i = 1 ∨ x i = -1) ∧ (y i = 0 ∨ y i = 1 ∨ y i = -1)) ∧
    signedStar = vecMulVec x y + vecMulVec y x := by
  refine Matrix.hollow_rank_two_signed_factorization signedStar ?_ rank_signedStar ?_ ?_
  · change signedStarᵀ = signedStar
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [signedStar]

end CW.Examples

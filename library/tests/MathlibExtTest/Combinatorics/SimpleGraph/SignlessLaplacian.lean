/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.SignlessLaplacian
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open SimpleGraph Matrix Polynomial

-- The claw and its complement (an isolated vertex and a triangle) have the same signless
-- spectrum, but only the claw is bipartite. Comparing Q across graphs is not the criterion:
-- one must compare L and Q of the same graph (Brouwer–Haemers, §1.3.6, p. 16).
private abbrev claw := starGraph (0 : Fin 4)

private lemma degrees (i : Fin 4) : claw.degree i = if i = 0 then 3 else 1 := by
  by_cases h : i = 0
  · subst i; simp [degree_starGraph_center]
  · simp [h, degree_starGraph_of_ne_center h]

private lemma qClaw : (claw.signlessLapMatrix ℝ) = !![3, 1, 1, 1; 1, 1, 0, 0;
    1, 0, 1, 0; 1, 0, 0, 1] := by
  ext i j; simp only [signlessLapMatrix, degMatrix, degrees]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma qComplement : (clawᶜ.signlessLapMatrix ℝ) = !![0, 0, 0, 0; 0, 2, 1, 1;
    0, 1, 2, 1; 0, 1, 1, 2] := by
  ext i j; simp only [signlessLapMatrix, degMatrix, degree_compl, Fintype.card_fin, degrees]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma polys : (claw.signlessLapMatrix ℝ).charpoly = X * (X - 1)^2 * (X - 4) ∧
    (clawᶜ.signlessLapMatrix ℝ).charpoly = X * (X - 1)^2 * (X - 4) := by
  have c2 : C (2 : ℝ) = (2 : ℝ[X]) := map_ofNat ..
  have c3 : C (3 : ℝ) = (3 : ℝ[X]) := map_ofNat ..
  rw [qClaw, qComplement]; constructor <;> rw [Matrix.charpoly, det_succ_row_zero] <;>
    simp only [Fin.sum_univ_four, det_fin_three, submatrix_apply, charmatrix_apply,
      diagonal_apply] <;>
    norm_num [Fin.succAbove, Fin.ext_iff, c2, c3] <;> ring

private lemma clawBip : claw.IsBipartite := IsBipartite.starGraph _

private lemma complementNotBip : ¬clawᶜ.IsBipartite := by
  rintro ⟨c⟩
  have colors : c 1 ≠ c 2 ∧ c 2 ≠ c 3 ∧ c 1 ≠ c 3 := by
    refine ⟨c.valid ?_, c.valid ?_, c.valid ?_⟩ <;> simp [compl_adj, starGraph_adj]
  have := (c 1).isLt; have := (c 2).isLt; have := (c 3).isLt
  simp only [ne_eq, Fin.ext_iff] at colors; omega

example : claw.IsBipartite ∧ ¬clawᶜ.IsBipartite ∧
    (claw.signlessLapMatrix ℝ).charpoly = (clawᶜ.signlessLapMatrix ℝ).charpoly ∧
    (claw.lapMatrix ℝ).charpoly = (claw.signlessLapMatrix ℝ).charpoly ∧
    (clawᶜ.lapMatrix ℝ).charpoly ≠ (clawᶜ.signlessLapMatrix ℝ).charpoly :=
  ⟨clawBip, complementNotBip, polys.1.trans polys.2.symm,
    claw.isBipartite_iff_lapMatrix_charpoly_eq_signless.mp clawBip,
    fun h => complementNotBip (clawᶜ.isBipartite_iff_lapMatrix_charpoly_eq_signless.mpr h)⟩

-- The non-bipartite triangle contributes no zero of Q. Its isolated companion contributes one.
example : Nat.card {c : clawᶜ.ConnectedComponent // c.toSimpleGraph.IsBipartite} = 1 := by
  rw [← signlessLapMatrix_rootMultiplicity_zero, polys.2]
  have h : ¬IsRoot ((X - 1)^2 * (X - 4) : ℝ[X]) 0 := by norm_num [IsRoot]
  rw [mul_assoc, rootMultiplicity_mul (by exact mul_ne_zero X_ne_zero (fun e => h (by simp [e]))),
    rootMultiplicity_eq_zero h, add_zero]
  simpa only [map_zero, sub_zero] using (rootMultiplicity_X_sub_C_self (x := (0 : ℝ)))

-- Over characteristic two the matrices themselves coincide on every graph.
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix (ZMod 2) = G.signlessLapMatrix (ZMod 2) := by
  ext i j; simp [lapMatrix, signlessLapMatrix, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

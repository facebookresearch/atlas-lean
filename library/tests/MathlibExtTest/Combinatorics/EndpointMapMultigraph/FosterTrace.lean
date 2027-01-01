/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.EndpointMapMultigraph.FosterTrace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Adjugate

open EndpointMapMultigraph EndpointMapMultigraph.Foster Matrix Finset

-- A triangle with parallel, oppositely oriented edges on 0–1. Conductances total 2, 1, 3.
private abbrev a : Fin 4 → Fin 3 := ![0, 1, 0, 2]
private abbrev b : Fin 4 → Fin 3 := ![1, 0, 2, 1]
private noncomputable abbrev w : Fin 4 → ℝ := ![1, 1, 1, 3]
private lemma pos (e : Fin 4) : 0 < w e := by fin_cases e <;> norm_num [w]
private lemma loopless (e : Fin 4) : a e ≠ b e := by decide +revert +kernel
private lemma connected : (underlyingGraph a b).Connected := by
  constructor; intro i j; by_cases eq : i = j
  · subst j; exact .refl _
  · apply SimpleGraph.Adj.reachable; apply (underlyingGraph_adj a b).mpr; refine ⟨eq, ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact (eq rfl).elim | decide +kernel

private noncomputable abbrev T : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 2 / 3, 1 / 3; 2 / 5, 0, 3 / 5; 1 / 4, 3 / 4, 0]
private lemma transition_eq : transition a b w = T := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [transition, between, weightedDegree, Fin.sum_univ_succ, a, b, w, T]

-- Check an individual effective resistance independently with the grounded potential.
example : effectiveResistance a b w 0 2 = 5 / 11 := by
  let v : Fin 3 → ℝ := ![5 / 11, 2 / 11, 0]
  have solution : laplacian a b w *ᵥ v = Pi.single 0 1 - Pi.single 2 1 := by
    ext i; rw [laplacian_mulVec_apply]; fin_cases i <;>
      norm_num [weightedDegree, neighbourSum, Fin.sum_univ_succ, v, w, a, b, Pi.single_apply]
  have eq := (effectiveResistance_eq_sub_of_laplacian_mulVec a b (fun e => (pos e).le)
    (by decide : (0 : Fin 3) ≠ 2) solution).1
  simpa [v] using eq

private lemma first_four (k : ℕ) : profile a b w k = 2 * ((∑ i ∈ range k, (T ^ i).trace) - k) := by
  rw [higher_foster a b pos loopless connected, transition_eq]

example : profile a b w 1 = 4 ∧ profile a b w 2 = 2 ∧
    profile a b w 3 = 16 / 5 ∧ profile a b w 4 = 12 / 5 := by
  simp only [first_four]
  norm_num [sum_range_succ, pow_succ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_succ, T, Matrix.one_apply]

-- The exact inverse checks the discounted profile at z = 1/2 without a norm estimate.
private noncomputable abbrev M := (1 : Matrix (Fin 3) (Fin 3) ℝ) - (1 / 2 : ℝ) • T
example : (∑ x, ∑ y, weightedDegree a b w x * ((1 / 2 : ℝ) * M⁻¹ x y) *
    effectiveResistance a b w x y) = 50 / 31 := by
  have rule := discounted_foster a b pos loopless connected (z := 1 / 2) (by norm_num) (by norm_num)
  dsimp only at rule; rw [transition_eq] at rule
  norm_num only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at rule
  change _ = 1 * (M⁻¹.trace - 2) at rule
  rw [rule]; norm_num [M, Matrix.inv_def, Matrix.det_fin_three, Matrix.trace, Matrix.diag,
    Matrix.adjugate_fin_three, Fin.sum_univ_succ, Matrix.one_apply, T]

-- On the star K₁,₃ and the cycle C₄, after two steps the walk is
-- uniform on its starting part. Their normalized walks have the same traces
-- although their adjacency spectra differ. Edge directions here are arbitrary.
private abbrev starA : Fin 3 → Fin 4 := ![0,0,0]
private abbrev starB : Fin 3 → Fin 4 := ![1,2,3]
private abbrev squareA : Fin 4 → Fin 4 := ![0,1,2,3]
private abbrev squareB : Fin 4 → Fin 4 := ![1,2,3,0]
private lemma starConnected : (underlyingGraph starA starB).Connected := by
  constructor; intro i j
  have toRoot (x : Fin 4) : (underlyingGraph starA starB).Reachable 0 x := by
    fin_cases x
    · exact .refl _
    all_goals apply SimpleGraph.Adj.reachable; apply (underlyingGraph_adj ..).mpr; decide +kernel
  exact (toRoot i).symm.trans (toRoot j)
private lemma squareConnected : (underlyingGraph squareA squareB).Connected := by
  constructor; intro i j
  have edge (x y : Fin 4) (h : (underlyingGraph squareA squareB).Adj x y) := h.reachable
  have step (x y : Fin 4) (h : x ≠ y ∧ ∃ i, (squareA i = x ∧ squareB i = y) ∨
      (squareA i = y ∧ squareB i = x)) := edge x y ((underlyingGraph_adj ..).mpr h)
  have toRoot (x : Fin 4) : (underlyingGraph squareA squareB).Reachable 0 x := by
    fin_cases x
    · exact .refl _
    · exact step 0 1 (by decide +kernel)
    · exact (step 0 1 (by decide +kernel)).trans (step 1 2 (by decide +kernel))
    · exact step 0 3 (by decide +kernel)
  exact (toRoot i).symm.trans (toRoot j)
example : (transition starA starB (fun _ => 1)).charpoly =
    (transition squareA squareB (fun _ => 1)).charpoly ∧
    ∀ k, profile starA starB (fun _ => 1) k = profile squareA squareB (fun _ => 1) k := by
  have h := profile_cospectral_iff starA starB (w := fun _ => 1) squareA squareB (fun _ => 1)
    (by intro; norm_num) (by decide +kernel) starConnected (by intro; norm_num)
    (by decide +kernel) squareConnected
  have s : transition starA starB (fun _ => 1) =
      (!![0,1/3,1/3,1/3; 1,0,0,0; 1,0,0,0; 1,0,0,0] : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [transition, between, weightedDegree, starA, starB, Fin.sum_univ_succ]
  have c : transition squareA squareB (fun _ => 1) =
      (!![0,1/2,0,1/2; 1/2,0,1/2,0; 0,1/2,0,1/2; 1/2,0,1/2,0] : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [transition, between, weightedDegree, squareA, squareB, Fin.sum_univ_succ]
  have eq : (transition starA starB (fun _ => 1)).charpoly =
      (transition squareA squareB (fun _ => 1)).charpoly := by
    rw [s, c, Matrix.charpoly, Matrix.charpoly]
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_fin_zero]
    norm_num [Matrix.charmatrix_apply, Matrix.submatrix_apply, Fin.succAbove, Matrix.diagonal_apply]
    ring_nf
    have a : Polynomial.C (1 / 3 : ℝ) * 3 = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using
        congrArg (Polynomial.C : ℝ →+* Polynomial ℝ) (show (1 / 3 : ℝ) * 3 = 1 by norm_num)
    have b : Polynomial.C (1 / 2 : ℝ) ^ 2 * 4 = 1 := by
      simpa only [map_mul, map_pow, map_ofNat, map_one] using
        congrArg (Polynomial.C : ℝ →+* Polynomial ℝ) (show (1 / 2 : ℝ) ^ 2 * 4 = 1 by norm_num)
    rw [mul_assoc, a, mul_assoc, b]
  exact ⟨eq, h.2.mp eq⟩

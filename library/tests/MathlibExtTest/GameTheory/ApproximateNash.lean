/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.GameTheory.ApproximateNash

/-! # Tests for additive approximate Nash equilibrium

The one-player cost game and the bimatrix payoff game have pure profiles with
deviation gaps of one and uniform profiles with gaps of one half. The tests
compute both gaps, verify that equality with the tolerance is allowed, and test
zero and negative tolerance. The two bimatrix failures isolate the row and column
conditions. The final clients turn zero-tolerance examples into exact equilibria
using the public equivalences.
-/

namespace MathlibExtTest.GameTheory.ApproximateNash

open Convexity MathlibExt.GameTheory
open MathlibExt.GameTheory.MixedNashExistence (expectedPayoff pureExpectedPayoff IsMixedNash)
open MathlibExt.GameTheory.LemkeHowsonWanted (bilinPayoff IsBimatrixNash)

private def cost (i : Unit) (a : Unit → Fin 2) : ℝ := if a i = 0 then 1 else 0

private noncomputable def atAction (a : Fin 2) (_ : Unit) : StdSimplex ℝ (Fin 2) :=
  StdSimplex.single a

private noncomputable def half : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two])

private lemma expected_cost (σ : Unit → StdSimplex ℝ (Fin 2)) (i : Unit) :
    expectedPayoff cost σ i = (σ i).weights 0 := by
  cases i
  rw [expectedPayoff, ← (Equiv.funUnique Unit (Fin 2)).symm.sum_comp]
  simp [Fin.sum_univ_two, cost, Equiv.funUnique, Equiv.piUnique]

private lemma deviating_cost (σ : Unit → StdSimplex ℝ (Fin 2)) (i : Unit) (a : Fin 2) :
    pureExpectedPayoff cost σ i a = if a = 0 then 1 else 0 := by
  rw [pureExpectedPayoff, expected_cost, Function.update_self]
  by_cases h : a = 0
  · simp [Finsupp.single_apply, h]
  · simp [Finsupp.single_apply, h, Ne.symm h]

-- Action 0 costs one; deviating to action 1 saves exactly one.
example : IsAdditiveApproxNashCost 1 cost (atAction 0) := by
  refine ⟨by norm_num, fun i a => ?_⟩
  fin_cases a <;> norm_num [expected_cost, deviating_cost, atAction, Finsupp.single_apply]

example : ¬ IsAdditiveApproxNashCost (1 / 2) cost (atAction 0) := by
  intro h
  have hdev := h.2 () 1
  norm_num [expected_cost, deviating_cost, atAction, Finsupp.single_apply] at hdev

-- Averaging the two actions reduces the current cost, and hence the gap, to one half.
example : IsAdditiveApproxNashCost (1 / 2) cost (fun _ => half) := by
  refine ⟨by norm_num, fun i a => ?_⟩
  fin_cases a <;> norm_num [expected_cost, deviating_cost, half]

private lemma cost_zero : IsAdditiveApproxNashCost 0 cost (atAction 1) := by
  refine ⟨le_rfl, fun i a => ?_⟩
  fin_cases a <;> norm_num [expected_cost, deviating_cost, atAction, Finsupp.single_apply]

-- The tolerance restriction still applies when there are no players to deviate.
example (c : Empty → (Empty → Fin 2) → ℝ) (σ : Empty → StdSimplex ℝ (Fin 2)) :
    ¬ IsAdditiveApproxNashCost (-1) c σ := by
  intro h
  have hε := h.1
  norm_num at hε

-- Each player strictly prefers its action 1; payoffs need not be in `[0, 1]`.
private def A (i : Fin 2) (_ : Fin 2) : ℝ := if i = 0 then -1 else 0
private def B (_ : Fin 2) (j : Fin 2) : ℝ := if j = 0 then 2 else 3

example : IsAdditiveApproxBimatrixNash 1 A B (StdSimplex.single 0) (StdSimplex.single 0) := by
  refine ⟨by norm_num, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> norm_num [bilinPayoff, A, Fin.sum_univ_two, Finsupp.single_apply]
  · fin_cases j <;> norm_num [bilinPayoff, B, Fin.sum_univ_two, Finsupp.single_apply]

-- A mixed strategy can put positive weight on an action one below the best, yet lose only half.
example : IsAdditiveApproxBimatrixNash (1 / 2) A B half half := by
  refine ⟨by norm_num, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> norm_num [bilinPayoff, A, half, Fin.sum_univ_two, Finsupp.single_apply]
  · fin_cases j <;> norm_num [bilinPayoff, B, half, Fin.sum_univ_two, Finsupp.single_apply]

example : ¬ IsAdditiveApproxBimatrixNash (1 / 2) A B
    (StdSimplex.single 0) (StdSimplex.single 1) := by
  intro h
  have hrow := h.2.1 1
  norm_num [bilinPayoff, A, Fin.sum_univ_two, Finsupp.single_apply] at hrow

example : ¬ IsAdditiveApproxBimatrixNash (1 / 2) A B
    (StdSimplex.single 1) (StdSimplex.single 0) := by
  intro h
  have hcol := h.2.2 1
  norm_num [bilinPayoff, B, Fin.sum_univ_two, Finsupp.single_apply] at hcol

private lemma bimatrix_zero :
    IsAdditiveApproxBimatrixNash 0 A B (StdSimplex.single 1) (StdSimplex.single 1) := by
  refine ⟨le_rfl, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> norm_num [bilinPayoff, A, Fin.sum_univ_two, Finsupp.single_apply]
  · fin_cases j <;> norm_num [bilinPayoff, B, Fin.sum_univ_two, Finsupp.single_apply]

example : ¬ IsAdditiveApproxBimatrixNash (-1) A B (StdSimplex.single 1) (StdSimplex.single 1) := by
  intro h
  have hε := h.1
  norm_num at hε

example : IsMixedNash (fun i s => -cost i s) (atAction 1) :=
  (isAdditiveApproxNashCost_zero_iff_isMixedNash _ _).mp cost_zero

example : IsBimatrixNash A B (StdSimplex.single 1) (StdSimplex.single 1) :=
  (isAdditiveApproxBimatrixNash_zero_iff_isBimatrixNash _ _ _ _).mp bimatrix_zero

end MathlibExtTest.GameTheory.ApproximateNash

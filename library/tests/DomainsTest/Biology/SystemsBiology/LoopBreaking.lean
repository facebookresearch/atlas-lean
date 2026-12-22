/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.SystemsBiology.LoopBreaking
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # A two-stage loop with a repeated pole and a zero-frequency crossing -/

noncomputable section

namespace DomainsTest.Biology.SystemsBiology.LoopBreaking

open Domains.Biology.SystemsBiology.LoopBreaking Matrix Polynomial

private def twoStageLoop (g : ℝ) : Linearization 2 where
  A := !![-1, 0; 1, -1]
  B := ![1, 0]
  C := ![0, g]

private lemma stageDenominator (g : ℝ) :
    (twoStageLoop g).A.charpoly = (X - C (-1)) ^ 2 := by
  simp [twoStageLoop, charpoly, det_fin_two, sq]

private lemma stageNumerator (g : ℝ) : (twoStageLoop g).numerator = C g := by
  simp [twoStageLoop, Linearization.numerator, adjugate_fin_two, mulVec, dotProduct,
    Fin.sum_univ_two]

private lemma stageTransfer (g : ℝ) (s : ℂ) :
    (twoStageLoop g).transfer s = g * ((s + 1) ^ 2)⁻¹ := by
  simp [twoStageLoop, Linearization.transfer, Matrix.inv_def, Ring.inverse_eq_inv,
    adjugate_fin_two, det_fin_two, mulVec, dotProduct, Fin.sum_univ_two, sq]

private lemma stagePoleFree (w : ℝ) : Complex.I * w + 1 ≠ 0 := by
  intro h
  simpa using congrArg Complex.re h

private lemma stageCritical (g : ℝ) (hg : g ≠ 0) :
    (twoStageLoop g).criticalFrequencies = {0} := by
  ext w
  have hi : ((Complex.I * w + 1) ^ 2).im = 2 * w := by simp [sq, two_mul]
  simp [Linearization.criticalFrequencies, stageDenominator, stageTransfer,
    Complex.inv_im, div_eq_zero_iff, hg, stagePoleFree, hi]

private lemma stageMinimal (g : ℝ) (hg : g ≠ 0) : (twoStageLoop g).IsMinimal := by
  have roots : (X + 1 : ℝ[X]).aroots ℂ = {-1} := by
    simpa using aroots_X_sub_C (S := ℂ) (-1 : ℝ)
  have ha : (twoStageLoop g).alpha = 2 := by
    norm_num [Linearization.alpha, halfPlaneCounts, stageDenominator, stageNumerator,
      aroots_pow, roots, two_smul, Multiset.filter_singleton]
  simp [Linearization.IsMinimal, stageCritical g hg, Linearization.criticalBound, ha]

-- The hypotheses are compatible even at the crossing; the only label is zero.
example : A1 (fun _ : Unit => twoStageLoop 1) ∧
    A2 (fun _ : Unit => twoStageLoop 1) (fun _ : Fin 1 => fun _ => 0) := by
  constructor
  · refine ⟨fun _ w => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    simp [stageDenominator, stageNumerator, stagePoleFree]
  · refine ⟨fun _ => stageMinimal 1 one_ne_zero, fun _ => continuous_const, fun _ => ?_⟩
    have h : (Set.univ : Set (Fin 1)) = {0} := by
      ext i
      simp [Subsingleton.elim i (0 : Fin 1)]
    rw [stageCritical 1 one_ne_zero, h]
    simp

-- The gain hits one and the closed loop has a zero eigenvalue.
example : (twoStageLoop 1).transfer 0 = 1 ∧
    aeval (0 : ℂ) (twoStageLoop 1).closedLoop.charpoly = 0 := by
  constructor
  · simp [stageTransfer]
  · simp [Linearization.closedLoop, twoStageLoop, charpoly, det_fin_two, vecMulVec,
      vecHead, vecTail]

-- Equality does not count towards β, while increasing the gain past one does.
example : (twoStageLoop 1).beta = 0 ∧ (twoStageLoop 2).beta = 1 := by
  norm_num [Linearization.beta, stageCritical 1 one_ne_zero, stageCritical 2 (by norm_num),
    Set.ofPred_and, stageTransfer]

-- An unobserved integrator gives a common factor X. Cancelling it would hide the
-- violation of (A1) at zero, even though the reduced response is 1 / (s + 1).
example : ¬ A1 (fun _ : Unit =>
    (⟨!![0, 0; 0, -1], ![0, 1], ![0, 1]⟩ : Linearization 2)) := by
  intro h
  exact (h.1 () 0).2 (by simp [charpoly, det_fin_two])

end DomainsTest.Biology.SystemsBiology.LoopBreaking

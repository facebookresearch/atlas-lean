/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ConsensusGradientPlay
import Mathlib.Tactic

/-! # Tests for consensus optimization in a bilinear game

On the line with $A = B = 1$, $\gamma = 1$ and $\eta = 1/2$:

* the consensus step from $(1, 0)$ is $(1/2, 1/2)$, and every step multiplies the squared distance
  by $1/2$;
* the convergence theorem applies with $\sigma = L = 1$ and gives the same factor $1/2$;
* a simultaneous step multiplies the squared distance by $5/4$;
* the play tends to $(0, 0)$, while with $\eta = 2$ it does not.

Every hypothesis of the theorems is proved for these examples. -/

namespace MathlibExtTest.GameTheory.ConsensusGradientPlay

open MathlibExt.GameTheory.AlternatingGradientPlay MathlibExt.GameTheory.ConsensusGradientPlay
  Filter

/-- The consensus step from $(1, 0)$ with $A = B = 1$, $\gamma = 1$ and $\eta = 1/2$. -/
example : consensusStep ((1 : ℝ) • LinearMap.id) ((1 : ℝ) • LinearMap.id) (1 / 2) 1 (1, 0) =
    ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
  simp only [consensusStep, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, Prod.mk.injEq]
  norm_num

/-- Every consensus step multiplies the squared distance by $1/2$. -/
example (p : ℝ × ℝ) :
    sqDist (consensusStep ((1 : ℝ) • LinearMap.id) ((1 : ℝ) • LinearMap.id) (1 / 2) 1 p) =
      1 / 2 * sqDist p := by
  rw [sqDist_consensusStep_line]
  norm_num

/-- The convergence theorem with $\sigma = L = 1$ gives the factor $1/2$. -/
example (p₀ : ℝ × ℝ) (T : ℕ) :
    sqDist ((consensusStep (LinearMap.id : ℝ →ₗ[ℝ] ℝ) LinearMap.id (1 / 2) 1)^[T] p₀) ≤
      (1 / 2) ^ T * sqDist p₀ := by
  have h := (consensus_play_converges (A := (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (B := LinearMap.id)
    (η := 1 / 2) (γ := 1) (σ := 1) (L := 1) (fun _ _ => rfl) (by norm_num) (by norm_num)
    (fun y => by simp) (fun x => by simp) (fun y => by simp) (fun x => by simp)
    (by norm_num)).1 p₀ T
  norm_num at h
  exact h

/-- A simultaneous step multiplies the squared distance by $5/4$. -/
example (p : ℝ × ℝ) :
    sqDist (simultaneousStep (LinearMap.id : ℝ →ₗ[ℝ] ℝ) LinearMap.id (1 / 2) p) =
      5 / 4 * sqDist p := by
  rw [(step_identities (fun _ _ => rfl) (1 / 2) p).1]
  simp only [sqDist, LinearMap.id_apply]
  ring

/-- With $\eta = 1/2$ the play from $(1, 0)$ tends to $(0, 0)$. -/
example : Tendsto (fun T : ℕ => sqDist
    ((consensusStep ((1 : ℝ) • LinearMap.id) ((1 : ℝ) • LinearMap.id) (1 / 2) 1)^[T]
      ((1 : ℝ), (0 : ℝ)))) atTop (nhds 0) := by
  rw [tendsto_consensus_line_iff_of_pos (by norm_num) one_ne_zero _ (by simp)]
  norm_num

/-- With $\eta = 2$ the play from $(1, 0)$ does not tend to $(0, 0)$. -/
example : ¬ Tendsto (fun T : ℕ => sqDist
    ((consensusStep ((1 : ℝ) • LinearMap.id) ((1 : ℝ) • LinearMap.id) 2 1)^[T]
      ((1 : ℝ), (0 : ℝ)))) atTop (nhds 0) := by
  rw [tendsto_consensus_line_iff_of_pos (by norm_num) one_ne_zero _ (by simp)]
  norm_num

end MathlibExtTest.GameTheory.ConsensusGradientPlay

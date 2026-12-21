/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathlibExt.Analysis.Calculus.ContDiffTaylorAlgebra.Remainder
import Mathlib.Tactic.NormNum

/-! # Clients for the smooth Taylor remainder -/

open scoped ContDiff
open ContDiffTaylor MvPolynomial

noncomputable section

namespace ContDiffTaylorRemainderTest

local notation "E₀" => EuclideanSpace ℝ (Fin 0)
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- In dimension zero the remainder sum is empty at every order. -/
example (k : ℕ) {f : E₀ → ℝ} (hf : ContDiff ℝ (↑(k + 1 : ℕ) : WithTop ℕ∞) f) (x y : E₀) :
    f y = eval (fun i ↦ (y - x) i) (polynomial k f x) := by
  apply sub_eq_zero.mp
  simpa using sub_eval_polynomial_eq_sum (k := k) hf x y

private abbrev px : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 0
private abbrev py : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 1
private def mixed : E₂ → ℝ := (px : E₂ → ℝ) * (py : E₂ → ℝ)
private def point : E₂ := WithLp.toLp 2 (fun i ↦ if i = 0 then 2 else 3)

/-- The order-one remainder of `x₀ x₁` at the origin actually recovers `2 · 3` at `(2,3)`;
its ordered coefficients cannot all be zero. -/
example :
    (∑ u : Fin 2 → Fin 2, remainderCoeff 1 mixed 0 u point * ∏ j, point (u j)) = 6 := by
  have h : ContDiff ℝ 2 mixed := px.contDiff.mul py.contDiff
  have hT : eval (fun i ↦ (point - 0) i) (polynomial 1 mixed 0) = 0 := by
    rw [eval_polynomial]
    have h₀ : mixed 0 = 0 := by simp [mixed]
    have h₁ : fderiv ℝ mixed 0 point = 0 := by
      have hp : DifferentiableAt ℝ (px : E₂ → ℝ) 0 := px.differentiableAt
      have hq : DifferentiableAt ℝ (py : E₂ → ℝ) 0 := py.differentiableAt
      unfold mixed
      rw [fderiv_mul hp hq]
      simp
    simp [Finset.sum_range_succ, h₀, h₁]
  have heq := sub_eval_polynomial_eq_sum (k := 1) h (0 : E₂) point
  rw [hT] at heq
  simp only [sub_zero] at heq
  rw [← heq]
  norm_num [mixed, px, py, point, EuclideanSpace.proj]

private def flatFunction (x : E₁) : ℝ := expNegInvGlue (x 0)

private def flatSmooth : smoothFunctions E₁ :=
  ⟨flatFunction, by
    change ContDiff ℝ ∞ flatFunction
    let p : E₁ →L[ℝ] ℝ := EuclideanSpace.proj 0
    exact expNegInvGlue.contDiff.comp p.contDiff⟩

private theorem flatFunction_not_analytic : ¬ AnalyticAt ℝ flatFunction 0 := by
  intro hf
  let line : ℝ →L[ℝ] E₁ := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  have h : AnalyticAt ℝ flatFunction (line 0) := by simpa only [map_zero] using hf
  have heq : flatFunction ∘ line = expNegInvGlue := by
    funext t
    simp [flatFunction, line, PiLp.smul_apply]
  have hc : AnalyticAt ℝ (flatFunction ∘ line) 0 := h.comp (line.analyticAt 0)
  rw [heq] at hc
  exact expNegInvGlue.not_analyticAt_zero hc

/-- Membership in every required ideal power applies to a concrete smooth function that is
not analytic at the base point. -/
example (k : ℕ) : ¬ AnalyticAt ℝ flatFunction 0 ∧
    flatSmooth - aeval (increment 0) (polynomial k flatSmooth 0) ∈
      coordinateIdeal (0 : E₁) ^ (k + 1) :=
  ⟨flatFunction_not_analytic, sub_aeval_polynomial_mem_pow k flatSmooth 0⟩

end ContDiffTaylorRemainderTest

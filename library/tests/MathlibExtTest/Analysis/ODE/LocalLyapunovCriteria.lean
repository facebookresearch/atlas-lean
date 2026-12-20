/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.LocalLyapunovCriteria
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for local Lyapunov criteria -/

open Filter Metric Set MathlibExt.Analysis.ODE.LocalLyapunov
open scoped Topology

namespace MathlibExtTest.Analysis.ODE.LocalLyapunov

section ForwardExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set E} {f : E → E} {y : E} {γ : ℝ → E}

-- A normal import makes each part of the extension certificate available to callers.
example (h : IsForwardExtension D f y γ) : γ 0 = y := h.1

example (h : IsForwardExtension D f y γ) : IsIntegralCurveOn γ (fun _ => f) (Ici 0) := h.2.1

example (h : IsForwardExtension D f y γ) : MapsTo γ (Ici 0) D := h.2.2.1

example (h : IsForwardExtension D f y γ) {T : ℝ} (hT : 0 ≤ T) {η : ℝ → E}
    (h₀ : η 0 = y) (hη : IsIntegralCurveOn η (fun _ => f) (Icc 0 T))
    (hD : MapsTo η (Icc 0 T) D) : EqOn η γ (Icc 0 T) :=
  h.2.2.2 T hT η h₀ hη hD

end ForwardExtension

private lemma squareC1 : ContDiffOn ℝ 1 (fun x : ℝ => x ^ 2) (ball 0 1) :=
  (contDiff_id.pow 2).contDiffOn

private lemma squarePositive : (0 : ℝ) ^ 2 = 0 ∧
    ∀ x ∈ ball (0 : ℝ) 1, x ≠ 0 → 0 < x ^ 2 :=
  ⟨by norm_num, fun _ _ hx => sq_pos_of_ne_zero hx⟩

-- A conserved positive definite function gives genuine forward extensions, even on a proper
-- open domain. The constant nonzero motions below show why this does not imply attraction.
example : (∀ ε > 0, ∃ δ > 0, ∀ y ∈ ball (0 : ℝ) δ, ∃ γ,
    IsForwardExtension (ball 0 1) (fun _ => 0) y γ ∧ MapsTo γ (Ici 0) (ball 0 ε)) ∧
    (∀ δ > 0, ∃ y ∈ ball (0 : ℝ) δ, IsIntegralCurveOn (fun _ : ℝ => y)
      (fun _ _ => 0) (Ici 0) ∧ MapsTo (fun _ : ℝ => y) (Ici 0) (ball 0 1) ∧
        ¬ Tendsto (fun _ : ℝ => y) atTop (𝓝 0)) := by
  constructor
  · exact ((lyapunov_criteria isOpen_ball (LocallyLipschitz.const 0).locallyLipschitzOn
      rfl zero_lt_one Subset.rfl squareC1).1 squarePositive).1 (by simp)
  · intro δ hδ
    let y := min δ 1 / 2
    have hy : 0 < y := half_pos (lt_min hδ zero_lt_one)
    have hsmall : y < min δ 1 := half_lt_self (lt_min hδ zero_lt_one)
    have hd : dist y 0 = y := by rw [Real.dist_eq, sub_zero, abs_of_pos hy]
    refine ⟨y, mem_ball.mpr (hd.trans_lt (hsmall.trans_le (min_le_left ..))),
      fun t _ => hasDerivWithinAt_const t _ _,
      fun _ _ => mem_ball.mpr (hd.trans_lt (hsmall.trans_le (min_le_right ..))), ?_⟩
    intro h
    exact hy.ne' (tendsto_nhds_unique tendsto_const_nhds h)

-- A strict derivative away from zero gives convergence, not just a uniform bound.
example : ∃ δ > 0, ∀ y ∈ ball (0 : ℝ) δ, ∃ γ,
    IsForwardExtension (ball 0 1) (fun x => -x) y γ ∧ Tendsto γ atTop (𝓝 0) := by
  apply ((lyapunov_criteria isOpen_ball LipschitzWith.id.neg.locallyLipschitz.locallyLipschitzOn
    (by simp) zero_lt_one Subset.rfl squareC1).1 squarePositive).2
  intro x _ hx
  rw [fderiv_eq_deriv_mul, (hasDerivAt_pow 2 x).deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change 2 * x * (-x) < 0
  nlinarith [sq_pos_of_ne_zero hx]

-- For x' = x on the unit ball, V(x) = x changes sign; L_f V = V, including equality at zero.
-- Escape is witnessed while the solution still belongs to the original domain.
example : ∃ ε > 0, ∀ δ > 0, ∃ y ∈ ball (0 : ℝ) δ, ∃ T ≥ 0, ∃ γ : ℝ → ℝ, γ 0 = y ∧
    IsIntegralCurveOn γ (fun _ => id) (Icc 0 T) ∧ MapsTo γ (Icc 0 T) (ball 0 1) ∧
      ε ≤ dist (γ T) 0 := by
  apply (lyapunov_criteria (f := id) (V := id) isOpen_ball
    LipschitzWith.id.locallyLipschitz.locallyLipschitzOn rfl zero_lt_one Subset.rfl
    contDiff_id.contDiffOn).2 1 zero_lt_one
  · simp
  · apply Metric.mem_closure_iff.mpr
    intro δ hδ
    let y := min 1 δ / 2
    have hy : 0 < y := half_pos (lt_min zero_lt_one hδ)
    have hsmall : y < min 1 δ := half_lt_self (lt_min zero_lt_one hδ)
    refine ⟨y, ⟨?_, hy⟩, ?_⟩
    · simpa [Real.dist_eq, abs_of_pos hy] using hsmall.trans_le (min_le_left ..)
    · simpa [dist_comm (0 : ℝ) y, Real.dist_eq, abs_of_pos hy] using
        hsmall.trans_le (min_le_right ..)

end MathlibExtTest.Analysis.ODE.LocalLyapunov

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ChemostatFeedbackStabilization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Tests for global feedback stabilization of the chemostat

Independent computations for the Monod rate `S / (1 + S)` with `Sin = 2` and the target
`(Xstar, Sstar) = (1, 1)` at dilution `1/2`: the target is an equilibrium of the closed loop,
and with mortality the extra dilution switches off above `Sstar`. A client applies the theorem
to that rate with `p₀ = 1` and `b = 0`.
-/

open Filter Set
open scoped Topology
open WantedExt.Biology.ChemostatFeedbackStabilizationWanted

namespace DomainsTest.Biology.Dynamics.ChemostatFeedbackStabilization

-- Without mortality the target `(1, 1)` is an equilibrium at dilution `1/2`.
example (δ α : ℝ) :
    feedback (fun S ↦ S / (1 + S)) 0 (1 / 2) 1 1 δ α ![1, 1] = 1 / 2 ∧
      closedLoopField (fun S ↦ S / (1 + S)) 1 0 2 (1 / 2) 1 1 δ α ![1, 1] = 0 := by
  refine ⟨by norm_num [feedback], ?_⟩
  ext i
  fin_cases i <;> norm_num [closedLoopField, feedback]

-- With mortality `b = 1/4`, above the target substrate only the proportional term remains.
example (δ α : ℝ) :
    feedback (fun S ↦ S / (1 + S)) (1 / 4) (1 / 4) 1 1 δ α ![1, 3 / 2] = 3 / 10 := by
  norm_num [feedback]

-- Below the target substrate, `α = 0` adds `δ b |μ(S) - μ(Sstar)| / μ(Sstar) = δ / 12`.
example (δ : ℝ) :
    feedback (fun S ↦ S / (1 + S)) (1 / 4) (1 / 4) 1 1 δ 0 ![1, 1 / 2] = 1 / 6 + δ / 12 := by
  norm_num [feedback, abs_of_neg]
  ring

-- A client: for the Monod rate with `p₀ = 1` and `b = 0`, every forward solution from the state
-- space converges to `(1, 1)`, and the feedback is `μ(S) X`.
example : (∀ x : ℝ → Fin 2 → ℝ,
      IsIntegralCurveOn x
        (fun _ ↦ closedLoopField (fun S ↦ S / (1 + S)) 1 0 2 (1 / 2) 1 1 1 (1 / 2)) (Ici 0) →
      x 0 ∈ stateSpace 2 → Tendsto x atTop (𝓝 ![1, 1])) ∧
    ∀ x ∈ stateSpace 2,
      feedback (fun S ↦ S / (1 + S)) 0 (1 / 2) 1 1 1 (1 / 2) x = x 1 / (1 + x 1) * x 0 / 1 := by
  have hbdd : Bornology.IsBounded ((fun S : ℝ ↦ S / (1 + S)) '' Ici 0) := by
    refine (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
    rintro _ ⟨S, hS, rfl⟩
    have hS : (0 : ℝ) ≤ S := hS
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hsmooth : ContDiffOn ℝ 1 (fun S : ℝ ↦ S / (1 + S)) (Ici 0) :=
    contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun S hS ↦ by
      have hS : (0 : ℝ) ≤ S := hS
      positivity
  obtain ⟨-, -, -, -, -, -, -, hattr, -, -, hD⟩ := global_feedback_stabilization
    (fun S ↦ S / (1 + S)) 1 0 2 (1 / 2) 1 1 one_pos le_rfl hbdd hsmooth (by norm_num)
    (fun S hS ↦ by positivity) (by norm_num) one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) (fun S hS ↦ by have : (1 : ℝ) ≤ S := hS.1; positivity) 1 (1 / 2) one_pos
    (by norm_num) (by norm_num)
  exact ⟨hattr, hD rfl rfl⟩

end DomainsTest.Biology.Dynamics.ChemostatFeedbackStabilization

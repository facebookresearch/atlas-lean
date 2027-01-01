/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AntigenicityGlobal
import DomainsTest.Biology.Epidemiology.AntigenicityBounds
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Forward existence and continuation from the boundary of the admissible region. -/

open Domains.Biology.Epidemiology.Antigenicity
open DomainsTest.Biology.Epidemiology.Antigenicity
open Set

/-- The model's hyperbolic tangent example satisfies all saturation hypotheses. -/
example : Saturating Real.tanh where
  concave := by
    have hd : Differentiable ℝ Real.tanh := fun x => (Real.hasDerivAt_tanh x).differentiableAt
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hd.continuous.continuousOn
      hd.differentiableOn ?_
    intro x hx y _ hxy
    have hx₀ : 0 ≤ x := interior_subset hx
    have ht : 0 ≤ Real.tanh x := Real.tanh_zero.ge.trans (Real.strictMono_tanh.monotone hx₀)
    rw [(Real.hasDerivAt_tanh x).deriv, (Real.hasDerivAt_tanh y).deriv]
    exact sub_le_sub_left (pow_le_pow_left₀ ht (Real.strictMono_tanh.monotone hxy) 2) _
  zero := Real.tanh_zero
  slope := by simpa using Real.hasDerivAt_tanh 0
  limit := Real.tendsto_tanh_atTop
  bounded := ⟨1, fun x _ => (Real.abs_tanh_lt_one x).le⟩

/-- With zero burst and three initially vanishing coordinates the solution still exists
for every positive time, with strictly positive first coordinate. -/
example : ∃ x : ℝ → Fin 4 → ℝ, x 0 = ![1, 0, 0, 0] ∧
    ∀ t ≥ 0, HasDerivAt x (field (model 0 le_rfl) response (x t)) t ∧ 0 < x t 0 := by
  have hi : Admissible ![1, 0, 0, 0] := by norm_num [Admissible]
  obtain ⟨x, hx, hd, _⟩ := exists_global (model 0 le_rfl) response_saturating hi
  refine ⟨x, hx, fun t ht => ⟨hd t ht, ?_⟩⟩
  have hs : Solves (model 0 le_rfl) response x t := fun s h => (hd s h.1).hasDerivWithinAt
  exact (hs.admissible_and_total_le response_saturating (hx.symm ▸ hi)
    (right_mem_Icc.mpr ht)).1.1

/-- Every local solution from the scaled healthy equilibrium coincides with the
constant solution on its interval. -/
example (P : Parameters) {b : ℝ} {x : ℝ → Fin 4 → ℝ} (hs : Solves P response x b)
    (hx : x 0 = ![1, 0, 0, 0]) : EqOn x (fun _ => ![1, 0, 0, 0]) (Icc 0 b) := by
  let y : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hi : Admissible y := by norm_num [Admissible, y]
  have hz : field P response y = 0 := by
    ext i
    fin_cases i <;> simp [field, y, response_saturating.zero]
  obtain ⟨_, _, _, ha⟩ := exists_global P response_saturating hi
  have hconst : Solves P response (fun _ => y) b := by
    intro t _
    rw [hz]
    exact (hasDerivAt_const t y).hasDerivWithinAt
  exact (ha b x hx hs).symm.trans (ha b _ rfl hconst)

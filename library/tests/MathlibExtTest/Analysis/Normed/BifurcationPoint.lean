/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.BifurcationPoint
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter Topology MathlibExt.Analysis.Normed.BifurcationPoint

namespace MathlibExtTest.BifurcationPoint

/-- At $\mu = 0$ every state solves $\mu x = 0$, so $0$ is a bifurcation point of $\mu x = 0$ from
the zero branch. -/
example :
    IsBifurcationPoint (fun p : ℝ × ℝ => p.2 * p.1) (fun _ : (Set.univ : Set ℝ) => (0 : ℝ))
      ⟨0, trivial⟩ := by
  have hlim : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun j => 1 / ((j : ℝ) + 1), fun _ => ⟨0, trivial⟩, fun j => ⟨by simp, ?_⟩,
    tendsto_const_nhds, ?_⟩
  · exact one_div_ne_zero (by positivity)
  · simpa using hlim.norm

/-- Away from $\mu = 0$ the only solution of $\mu x = 0$ is the zero branch, so $1$ is not a
bifurcation point. -/
example :
    ¬ IsBifurcationPoint (fun p : ℝ × ℝ => p.2 * p.1) (fun _ : (Set.univ : Set ℝ) => (0 : ℝ))
      ⟨1, trivial⟩ := by
  rintro ⟨x, μ, h, hμ, -⟩
  obtain ⟨j, hj⟩ := (hμ.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).exists
  obtain ⟨h0, hne⟩ := h j
  have hμj : ((μ j : ℝ)) ≠ 0 := by positivity
  exact hne ((mul_eq_zero.1 h0).resolve_left hμj)

/-- The solutions $x = 1$ of $x(x - 1) = 0$ off the zero branch stay at distance $1$ from it, so no
parameter is a bifurcation point. -/
example (μs : (Set.univ : Set ℝ)) :
    ¬ IsBifurcationPoint (fun p : ℝ × ℝ => p.1 * (p.1 - 1))
      (fun _ : (Set.univ : Set ℝ) => (0 : ℝ)) μs := by
  rintro ⟨x, μ, h, -, hx⟩
  have h1 : ∀ j, x j = 1 := fun j => by
    obtain ⟨h0, hne⟩ := h j
    rcases mul_eq_zero.1 h0 with h' | h'
    · exact absurd h' hne
    · linarith
  simp only [h1, sub_zero, norm_one] at hx
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hx)

/-- The pitchfork $x(\mu - x^2) = 0$: the solutions $x = \sqrt{\mu}$ for $\mu > 0$ branch off the
zero branch at $\mu = 0$. -/
example :
    IsBifurcationPoint (fun p : ℝ × ℝ => p.1 * (p.2 - p.1 ^ 2))
      (fun _ : (Set.univ : Set ℝ) => (0 : ℝ)) ⟨0, trivial⟩ := by
  have hpos : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  have hlim : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun j => Real.sqrt (1 / ((j : ℝ) + 1)), fun j => ⟨1 / ((j : ℝ) + 1), trivial⟩,
    fun j => ⟨?_, (Real.sqrt_pos.2 (hpos j)).ne'⟩, hlim, ?_⟩
  · simp only
    rw [Real.sq_sqrt (hpos j).le, sub_self, mul_zero]
  · have h := (Real.continuous_sqrt.tendsto 0).comp hlim
    simpa [Function.comp_def] using h.norm

end MathlibExtTest.BifurcationPoint

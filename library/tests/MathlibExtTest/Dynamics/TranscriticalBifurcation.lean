/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.TranscriticalBifurcation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Testing the transcritical bifurcation theorem

For the normal form `x (μ - x)` the nontrivial branch has slope one, and the trivial
branch loses stability on the positive side.
-/

open Set MathlibExt.Dynamics.EquilibriumStability

example : ∃ ε > 0, ∃ φ : ℝ → ℝ, deriv φ 0 = 1 ∧ ∀ μ ∈ Ioo 0 ε,
    ¬ IsLyapunovStable (fun p => IsIntegralCurveOn p (fun _ x => x * (μ - x)) (Ici 0)) 0 univ := by
  let f (p : ℝ × ℝ) := p.1 * (p.2 - p.1)
  have hD (x μ : ℝ) : deriv (fun u => f (u, μ)) x = μ - 2 * x := by
    have h := ((hasDerivAt_id x).fun_mul ((hasDerivAt_id x).const_sub μ)).deriv
    simp only [id_eq, one_mul] at h
    exact h.trans (by ring)
  have hμ : deriv (fun μ => deriv (fun x => f (x, μ)) 0) 0 = 1 := by
    simp only [hD, mul_zero, sub_zero]; exact (hasDerivAt_id 0).deriv
  have hxx : deriv (fun x => deriv (fun u => f (u, 0)) x) 0 = -2 := by
    simp [hD]
  obtain ⟨_, _, ε, hε, φ, _, _, _, hs, _, _, _, _, _, hp⟩ :=
    transcritical_bifurcation univ f isOpen_univ trivial (by dsimp [f]; fun_prop)
      (by simp [f]) (by simp [hD]) (by rw [hμ]; norm_num) (by rw [hxx]; norm_num)
  exact ⟨ε, hε, φ, by rw [hs, hμ, hxx]; norm_num,
    fun μ h => ((hp (by rw [hμ]; norm_num)).1 μ h).1⟩

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.ReducedTrajectoryRescaling
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for reduced trajectory rescaling

For positive forward and catalytic rates, a nonnegative backward rate, and positive initial
concentration, a supplied positive trajectory with the reduced derivative rescales to a
strictly decreasing trajectory. A concrete choice of positive rates and initial concentration
checks the initial value, positivity and derivative at positive time, positive and negative
windows, and the clock identity for a positive enzyme concentration.

Source: J. Eilertsen, S. Schnell and S. Walcher, "Rigorous estimates for the quasi-steady
state approximation of the Michaelis–Menten reaction mechanism at low enzyme
concentrations", Nonlinear Analysis: Real World Applications 78 (2024), 104088,
https://doi.org/10.1016/j.nonrwa.2024.104088; arXiv:2305.12602v2, Section 1,
Equations (2)–(4) and footnote 1, for the reduced equation `ds/dt = -k₂ e₀ s / (K_M + s)`
and the initial value `s(0) = s₀`. The source does not prove the rescaled statement; the
forward change of variables uses `HasDerivAt.comp`.
-/

namespace DomainsTest.Biology.ReducedTrajectoryRescaling

open MathlibExt.Biology.Dynamics.MichaelisMenten
open Domains.Biology.ReducedTrajectoryRescaling

private theorem rescaled_strictly_decreasing
    (k₁ kb k₂ s₀ : ℝ) (Sbar : ℝ → ℝ)
    (hk₁ : 0 < k₁) (hkb : 0 ≤ kb) (hk₂ : 0 < k₂) (hs₀ : 0 < s₀)
    (hS_initial : Sbar 0 = s₀)
    (hS_pos : ∀ τ : ℝ, 0 ≤ τ → 0 < Sbar τ)
    (hS_deriv : ∀ τ : ℝ, 0 ≤ τ →
      HasDerivAt Sbar (-k₂ * Sbar τ / (michaelisConstant k₁ kb k₂ + Sbar τ)) τ) :
    let w : ℝ → ℝ := fun θ ↦
      Sbar ((s₀ + michaelisConstant k₁ kb k₂) * θ / k₂) / s₀
    StrictAntiOn w (Set.Ici 0) ∧ (∀ θ : ℝ, 0 < θ → 0 < w θ ∧ w θ < 1) := by
  let w : ℝ → ℝ := fun θ ↦
    Sbar ((s₀ + michaelisConstant k₁ kb k₂) * θ / k₂) / s₀
  have h := rescaled_positive_trajectory_solves_reduced k₁ kb k₂ s₀ Sbar
    hk₁ hkb hk₂ hs₀ hS_initial hS_pos hS_deriv
  have hκ : 0 < qssaKappa k₁ kb k₂ s₀ := div_pos (michaelisConstant_pos hk₁ hkb hk₂) hs₀
  have hanti : StrictAntiOn w (Set.Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    · intro θ hθ
      exact (h.2.2.1 θ hθ).1.continuousAt.continuousWithinAt
    · intro θ hθ
      have hθ₀ : 0 ≤ θ := by
        rw [interior_Ici] at hθ
        exact hθ.le
      rw [(h.2.2.1 θ hθ₀).1.deriv]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (neg_neg_of_pos (add_pos zero_lt_one hκ)) (h.2.1 θ hθ₀))
        (add_pos hκ (h.2.1 θ hθ₀))
  refine ⟨hanti, fun θ hθ ↦ ⟨h.2.1 θ hθ.le, ?_⟩⟩
  have hw_initial : w 0 = 1 := h.1
  simpa only [hw_initial] using hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hθ.le) hθ

private theorem concrete_rescaling
    (Sbar : ℝ → ℝ) (hS_initial : Sbar 0 = 4)
    (hS_pos : ∀ τ : ℝ, 0 ≤ τ → 0 < Sbar τ)
    (hS_deriv : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt Sbar (-3 * Sbar τ / (2 + Sbar τ)) τ) :
    let w : ℝ → ℝ := fun θ ↦ Sbar (2 * θ) / 4
    w 0 = 1 ∧ 0 < w 1 ∧
      HasDerivAt w (reducedField 2 1 3 4 (w 1)) 1 ∧
      IsReducedSolutionOn 2 1 3 4 2 w ∧ IsReducedSolutionOn 2 1 3 4 (-2) w ∧
      (∀ θ : ℝ,
        (1 / 5 : ℝ) * slowTimeScale 2 1 3 4 (1 / 5) * θ = 2 * θ ∧
          w θ = Sbar ((1 / 5 : ℝ) * slowTimeScale 2 1 3 4 (1 / 5) * θ) / 4) := by
  have hK : michaelisConstant 2 1 3 = 2 := by norm_num [michaelisConstant]
  have h := rescaled_positive_trajectory_solves_reduced 2 1 3 4 Sbar
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hS_initial hS_pos
    (fun τ hτ ↦ by simpa only [hK] using hS_deriv τ hτ)
  have hclock (θ : ℝ) : (4 + michaelisConstant 2 1 3) * θ / 3 = 2 * θ := by
    rw [hK]
    ring
  dsimp only at h ⊢
  simp only [hclock] at h
  refine ⟨h.1, h.2.1 1 zero_le_one, ?_, h.2.2.2.1 2, h.2.2.2.1 (-2), ?_⟩
  · rw [← (h.2.2.1 1 zero_le_one).2]
    exact (h.2.2.1 1 zero_le_one).1
  · exact h.2.2.2.2 (1 / 5) (by norm_num)

end DomainsTest.Biology.ReducedTrajectoryRescaling

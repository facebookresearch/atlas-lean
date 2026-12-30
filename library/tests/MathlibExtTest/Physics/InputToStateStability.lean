/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.InputToStateStability
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! # Input-to-state stability of the driven system `ẋ = d - x` -/

namespace MathlibExtTest.Physics.InputToStateStability

open WantedExt.Physics InnerProductSpace Filter
open scoped ContDiff

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def field (z : Plane × Plane) : Plane := z.2 - z.1

private theorem field_smooth : ContDiff ℝ 1 field := contDiff_snd.sub contDiff_fst

private theorem quadratic_gain : IsClassKInf (fun r : ℝ => r ^ 2) :=
  ⟨⟨(continuous_id.pow 2).continuousOn, fun _ hx _ _ h => pow_lt_pow_left₀ h hx two_ne_zero,
    by norm_num, fun r _ => sq_nonneg r⟩, tendsto_pow_atTop two_ne_zero⟩

private theorem energy_dissipates : IsISSLyapunovDiss field (fun x => ‖x‖ ^ 2) := by
  let q (r : ℝ) := r ^ 2
  refine ⟨contDiff_norm_sq ℝ, fun _ => sq_nonneg _, q, q, q, q, quadratic_gain, quadratic_gain,
    quadratic_gain, quadratic_gain.1, fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩
  intro x d
  simp only [field, q, inner_gradient_left, fderiv_norm_sq_apply, two_smul,
    add_apply, innerSL_apply_apply, inner_sub_right, real_inner_self_eq_norm_sq]
  nlinarith [real_inner_le_norm x d, sq_nonneg (‖x‖ - ‖d‖)]

private theorem energy_decays_above_gain : IsISSLyapunov field (fun x => ‖x‖ ^ 2) :=
  ((input_to_state_stable_iff_iss_lyapunov field field_smooth (by simp [field])).2 _).mpr
    energy_dissipates

private theorem field_stable : IsInputToStateStable field :=
  (input_to_state_stable_iff_iss_lyapunov field field_smooth (by simp [field])).1.mpr
    ⟨_, energy_decays_above_gain⟩

example : ∃ V : Plane → ℝ, ContDiff ℝ ∞ V ∧ V 0 = 0 ∧
    ∀ x ≠ 0, 0 < V x ∧ 0 < ⟪gradient V x, x⟫_ℝ := by
  obtain ⟨V, hs, hn, a₁, a₂, a₃, χ, h₁, h₂, h₃, hχ, hb, hdec⟩ :=
    (input_to_state_stable_iff_iss_lyapunov field field_smooth (by simp [field])).1.mp field_stable
  refine ⟨V, hs, le_antisymm ?_ (hn 0), ?_⟩
  · simpa only [norm_zero, h₂.1.2.2.1] using (hb 0).2
  · intro x hx
    have hpos {a : ℝ → ℝ} (h : IsClassK a) : 0 < a ‖x‖ := by
      simpa only [h.2.2.1] using h.2.1 (le_refl 0) (norm_nonneg x) (norm_pos_iff.mpr hx)
    have hd := hdec x 0 (by simp [hχ.2.2.1])
    simp only [field, zero_sub, inner_neg_right, neg_le_neg_iff] at hd
    exact ⟨(hpos h₁.1).trans_le (hb x).1, (hpos h₃.1).trans_le hd⟩

example {V : Plane → ℝ} (hV : IsISSLyapunov field V) :
    ∃ σ, IsClassK σ ∧ ∀ x d, ⟪gradient V x, d - x⟫_ℝ ≤ σ ‖d‖ := by
  obtain ⟨_, _, _, _, a, σ, _, _, ha, hσ, _, hdec⟩ :=
    ((input_to_state_stable_iff_iss_lyapunov field field_smooth (by simp [field])).2 V).mp hV
  refine ⟨σ, hσ, fun x d => (hdec x d).trans ?_⟩
  linarith [ha.1.2.2.2 _ (norm_nonneg x)]

end MathlibExtTest.Physics.InputToStateStability

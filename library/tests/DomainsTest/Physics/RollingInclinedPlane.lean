/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.RollingInclinedPlane
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open WantedExt.Physics

-- For a unit hoop the sticking threshold is tan α / 2 and the speed from rest is √(g h).
example {g α μ t h : ℝ} (hg : 0 < g) (hα : 0 < α) (hlt : α < Real.pi / 2)
    {s v ω a β f : ℝ → ℝ}
    (hs : ∀ u : ℝ, 0 ≤ u → HasDerivAt s (v u) u)
    (hv : ∀ u : ℝ, 0 ≤ u → HasDerivAt v (a u) u)
    (hω : ∀ u : ℝ, 0 ≤ u → HasDerivAt ω (β u) u)
    (hroll : ∀ u : ℝ, 0 ≤ u → v u = ω u)
    (hforce : ∀ u : ℝ, 0 ≤ u → a u = g * Real.sin α - f u)
    (htorque : ∀ u : ℝ, 0 ≤ u → β u = f u)
    (hμ : 0 ≤ μ) (hv0 : v 0 = 0) (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hdrop : h = (s t - s 0) * Real.sin α) :
    ((∀ u : ℝ, 0 ≤ u → |f u| ≤ μ * (g * Real.cos α)) ↔ Real.tan α / 2 ≤ μ) ∧
      v t = Real.sqrt (g * h) := by
  obtain ⟨_, _, hbound, hspeed, _⟩ := rolling_without_slipping_inclined_plane
    1 1 1 g α one_pos one_pos zero_le_one hg hα hlt s v ω a β f hs hv hω
    (by simpa only [one_mul, sub_eq_zero] using hroll)
    (by simpa only [one_mul] using hforce) (by simpa only [one_mul] using htorque)
  constructor
  · simpa [one_add_one_eq_two] using hbound μ hμ
  · have heq := ((hspeed hv0 t ht).2 h hh hdrop).2
    convert heq using 2
    ring

-- At zero inertia and zero friction, the trajectory s(t) = t²/2 drops by t²/4.
-- Its speed is the nonnegative root, including at t = 0.
example (t h : ℝ) (ht : 0 ≤ t) (hh : h = t ^ 2 / 4) : t = Real.sqrt (4 * h) := by
  let α := Real.pi / 6
  have hsin : Real.sin α = 1 / 2 := Real.sin_pi_div_six
  have hs (t : ℝ) : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * (u * u)) t t := by
    apply (((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (1 / 2 : ℝ)).congr_deriv
    dsimp
    ring
  obtain ⟨_, _, _, hspeed, _⟩ := rolling_without_slipping_inclined_plane 1 1 0 2 α
    one_pos one_pos le_rfl (by norm_num) (by dsimp [α]; linarith [Real.pi_pos])
    (by dsimp [α]; linarith [Real.pi_pos]) (fun u => (1 / 2) * (u * u)) id id
    (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun u _ => hs u)
    (fun u _ => hasDerivAt_id u) (fun u _ => hasDerivAt_id u) (by simp)
    (by norm_num [hsin]) (by simp)
  have hdrop : h = (1 / 2 * (t * t) - 1 / 2 * (0 * 0)) * Real.sin α := by rw [hh, hsin]; ring
  have hnonneg : 0 ≤ h := by rw [hh]; positivity
  have heq := ((hspeed rfl t ht).2 h hnonneg hdrop).2
  simpa only [id_eq, zero_div, add_zero, div_one, show (2 : ℝ) * 2 = 4 by norm_num] using heq

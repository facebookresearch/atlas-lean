/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.Mechanics.LeapfrogDispersion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the numerical dispersion of the leapfrog oscillator

With `ω = h = 1` the leapfrog angle is `θ = π / 3`. The zero trajectory satisfies the scheme, and
the phase-advance clause then gives `3 < π`. Every trajectory with `ω = h = 1` repeats with
period six, by the closed form. The expansion clause gives `2 arcsin (u / 2) / u → 1` as
`u → 0⁺`, and the phase-error clause bounds the excess phase after `N` steps by a constant times
`N`.
-/

open Filter Topology Real

namespace DomainsTest.Physics.Mechanics.LeapfrogDispersion

open WantedExt.Physics

/-- With `ω = h = 1` the leapfrog angle `2 arcsin (ω h / 2)` is `π / 3`. -/
theorem angle_one_one : 2 * arcsin (1 * 1 / 2) = π / 3 := by
  have h : arcsin (1 / 2) = π / 6 := by
    rw [← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  rw [show (1 : ℝ) * 1 / 2 = 1 / 2 by norm_num, h]
  ring

/-- The zero trajectory satisfies the scheme with `ω = h = 1`, and the phase advance `ω < θ / h`
then reads `1 < π / 3`. -/
example : 3 < π := by
  have h := (leapfrog_dispersion (ω := 1) (h := 1) one_pos one_pos (by norm_num)
    (fun _ => 0) (fun _ => 0) (fun _ => by ring) (fun _ => by ring)).2.1
  rw [angle_one_one] at h
  linarith

/-- With `ω = h = 1` the cosine of the leapfrog angle is `1 / 2`. -/
example : cos (2 * arcsin (1 * 1 / 2)) = 1 / 2 := by
  have h := (leapfrog_dispersion (ω := 1) (h := 1) one_pos one_pos (by norm_num)
    (fun _ => 0) (fun _ => 0) (fun _ => by ring) (fun _ => by ring)).1.2.1
  rw [h]
  norm_num

/-- With `ω = h = 1` every trajectory of the scheme repeats with period six. -/
example (x v : ℕ → ℝ) (hx : ∀ n, x (n + 1) = x n + 1 * v n)
    (hv : ∀ n, v (n + 1) = v n - 1 * 1 ^ 2 * x (n + 1)) (n : ℕ) : x (n + 6) = x n := by
  obtain ⟨A, φ, hA⟩ := (leapfrog_dispersion one_pos one_pos (by norm_num) x v hx hv).1.2.2
  simp only [angle_one_one] at hA
  rw [hA, hA]
  push_cast
  rw [show ((n : ℝ) + 6) * (π / 3) + φ = n * (π / 3) + φ + 2 * π by ring, cos_add_two_pi]

/-- The expansion clause gives `2 arcsin (u / 2) / u → 1` as `u → 0⁺`. -/
example : Tendsto (fun u : ℝ => 2 * arcsin (u / 2) / u) (𝓝[>] 0) (𝓝 1) := by
  have hO := (leapfrog_dispersion (ω := 1) (h := 1) one_pos one_pos (by norm_num)
    (fun _ => 0) (fun _ => 0) (fun _ => by ring) (fun _ => by ring)).2.2.1
  have h6 : Tendsto (fun u : ℝ => u ^ 6) (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuous_pow 6).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  have hpoly : Tendsto (fun u : ℝ => 1 + u ^ 2 / 24 + 3 * u ^ 4 / 640) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun u : ℝ => 1 + u ^ 2 / 24 + 3 * u ^ 4 / 640 := by fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  simpa using (hO.trans_tendsto h6).add hpoly

/-- The phase-error clause bounds the excess phase after `N` steps with `ω = h = 1`, over the
leading term `N / 24`, by `C N` for one constant `C`. -/
example : ∃ C : ℝ, ∀ N : ℕ, |(π / 3 - 1) * N - N / 24| ≤ C * N := by
  obtain ⟨C, hC⟩ := (leapfrog_dispersion (ω := 1) (h := 1) one_pos one_pos (by norm_num)
    (fun _ => 0) (fun _ => 0) (fun _ => by ring) (fun _ => by ring)).2.2.2
  refine ⟨C, fun N => ?_⟩
  have h := hC 1 1 N one_pos one_pos (by norm_num)
  rw [angle_one_one] at h
  simpa using h

end DomainsTest.Physics.Mechanics.LeapfrogDispersion

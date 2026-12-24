/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SplicingKinetics

/-!
# Tests for splicing kinetics and RNA velocity

With transcription rate `α = 2`, splicing rate `β = 1` and degradation rate `γ = 2`, the steady
state is `(u*, s*) = (2, 1)` and `γ̃ = 2`. A solution started at the steady state stays there.
Both branches of `spliced` are checked away from `t = 0`. The steady states of
`(β, γ) = (1, 2)` and `(3, 6)` coincide, while those of `(1, 2)` and `(1, 3)` differ. A pulse
recovers its transcription rate.
-/

namespace DomainsTest.Biology.Dynamics.SplicingKinetics

open Domains.Biology.Dynamics.SplicingKinetics
open MathlibExt.Biology.Biophysics.CompartmentKinetics (amount)

-- The steady state of `u̇ = 2 - u`, `ṡ = u - 2s` is `(2, 1)`.
example : (2 - 1 * (2 : ℝ) = 0 ∧ rnaVelocity 1 2 2 1 = 0) :=
  ((splicing_steady_state one_ne_zero two_pos).1 2 2 1).mpr ⟨by norm_num, by norm_num⟩

-- Resonant branch (`β = γ = 1`, `α = 0`, `u₀ = 1`, `s₀ = 0`) away from `t = 0`.
example (t : ℝ) : spliced 0 1 1 1 0 t = t * Real.exp (-1 * t) := by
  simp [spliced]

-- Non-resonant branch (`β = 1`, `γ = 2`, `α = 0`, `u₀ = 1`, `s₀ = 0`) away from `t = 0`.
example (t : ℝ) : spliced 0 1 2 1 0 t = Real.exp (-1 * t) - Real.exp (-2 * t) := by
  simp only [spliced, show (1 : ℝ) ≠ 2 by norm_num, ite_false]
  ring

-- The explicit pair solves the model.
example : IsSplicingSolution 2 1 2 2 1 (amount 1 2 2) (spliced 2 1 2 2 1) :=
  (splicing_solution (α := 2) (β := 1) 2 1 two_ne_zero).1

-- A solution started at the steady state stays there.
example (u s : ℝ → ℝ) (h : IsSplicingSolution 2 1 2 2 1 u s) (t : ℝ) (ht : 0 ≤ t) :
    u t = 2 ∧ s t = 1 := by
  have hsol := splicing_solution (α := 2) (β := 1) 2 1 two_ne_zero
  obtain ⟨hu, hs⟩ := hsol.2.1 u s h t ht
  rw [hu, hs, hsol.2.2.1 one_ne_zero t]
  constructor
  · ring
  · simp only [spliced, show (1 : ℝ) ≠ 2 by norm_num, ite_false]
    ring

-- Same ratio `γ / β = 2`: the same steady states.
example : steadyStates 1 2 = steadyStates 3 6 :=
  ((splicing_steady_state one_ne_zero two_pos).2.2.2.1 3 6 three_ne_zero (by norm_num)).mpr
    (by norm_num)

-- Different ratios: different steady states.
example : steadyStates 1 2 ≠ steadyStates 1 3 := fun h =>
  absurd (((splicing_steady_state one_ne_zero two_pos).2.2.2.1 1 3 one_ne_zero three_pos).mp h)
    (by norm_num)

-- A pulse with `ρ = 1` recovers its transcription rate from labelled unspliced RNA.
example (u s : ℝ → ℝ) (h : IsSplicingSolution 2 1 2 0 0 u s) (t : ℝ) (ht : 0 < t) :
    (2 : ℝ) = 1 * u t / (1 - Real.exp (-1 * t)) :=
  ((splicing_labelling one_ne_zero two_ne_zero).2.2 2 u s h t ht).1

-- A chase with `β = 1`, `γ = 2` from `(u₀, s₀) = (1, 0)`.
example (u s : ℝ → ℝ) (h : IsSplicingSolution 0 1 2 1 0 u s) (t : ℝ) (ht : 0 ≤ t) :
    u t = Real.exp (-1 * t) ∧ s t = Real.exp (-1 * t) - Real.exp (-2 * t) := by
  obtain ⟨hu, hs⟩ := (splicing_labelling one_ne_zero two_ne_zero).2.1 (by norm_num) 1 0 u s h t ht
  rw [hu, hs]
  constructor
  · ring
  · ring

end DomainsTest.Biology.Dynamics.SplicingKinetics

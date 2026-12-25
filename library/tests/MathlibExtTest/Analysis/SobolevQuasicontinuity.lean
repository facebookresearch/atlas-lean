/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SobolevQuasicontinuity

/-! # Tests for Sobolev quasicontinuity -/

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
open WantedExt.Analysis.SobolevQuasicontinuityWanted

example : (sobolevQuasicontinuity 1 2 one_lt_two).val (fun x => ‖x‖) :=
  sobolevQuasicontinuity_of_continuous one_lt_two continuous_norm

example : ¬ (sobolevQuasicontinuity 0 2 one_lt_two).val (fun _ => ⊤) := by
  intro h
  obtain ⟨x, _, htop⟩ := (ae_finite_of_sobolevQuasicontinuity one_lt_two h).exists
  exact htop rfl

example : ¬ (sobolevQuasicontinuity 1 2 one_lt_two).val (fun _ => ⊥) := by
  intro h
  obtain ⟨x, hbot, _⟩ := (ae_finite_of_sobolevQuasicontinuity one_lt_two h).exists
  exact hbot rfl

-- Each exceptional set still works after replacing both infinities by zero.
example {n : ℕ} {p : ℝ} (hp : 1 < p) {u : E n → EReal}
    (hu : (sobolevQuasicontinuity n p hp).val u) :
    (sobolevQuasicontinuity n p hp).val (fun x => (u x).toReal) := by
  apply ((sobolevQuasicontinuity n p hp).property _).mpr
  intro ε hε
  obtain ⟨G, hG, hcap, _, hc⟩ := ((sobolevQuasicontinuity n p hp).property u).mp hu ε hε
  exact ⟨G, hG, hcap, fun _ _ => ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, hc⟩

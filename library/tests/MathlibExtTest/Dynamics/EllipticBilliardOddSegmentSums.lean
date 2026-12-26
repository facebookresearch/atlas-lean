/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.EllipticBilliard.Step
import MathlibExt.Dynamics.EllipticBilliard.Length
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the directed half-step and its length

Either axis ratio reaching one can prevent a forward step. For two concentric
circles with radii two and one, each directed step has constant length.
-/

open Real MathlibExt.Dynamics.EllipticBilliard

-- Dropping either strict inequality can destroy existence at an axis.
example (q : ℝ) : ¬ ∃ u, Link 1 q 0 u := by
  rintro ⟨u, hu⟩
  have hs := sin_pos_of_pos_of_lt_pi hu.1 (by simpa using hu.2.1)
  have hc : cos u = 1 := by simpa [pairing] using hu.2.2
  have he := sin_sq_add_cos_sq u
  rw [hc] at he
  nlinarith

example (p : ℝ) : ¬ ∃ u, Link p 1 (π / 2) u := by
  rintro ⟨u, hu⟩
  have hs : 0 < sin (u - π / 2) :=
    sin_pos_of_pos_of_lt_pi (sub_pos.mpr hu.1) (by linarith only [hu.2.1])
  rw [sin_sub, cos_pi_div_two, sin_pi_div_two] at hs
  have hc : sin u = 1 := by simpa [pairing] using hu.2.2
  have he := sin_sq_add_cos_sq u
  rw [hc] at he
  nlinarith

-- A concentric circle of radius one in a table of radius two.
private lemma circle_link (t : ℝ) : Link (2 / 1) (2 / 1) t (t + π / 3) := by
  refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_⟩
  unfold pairing
  rw [div_one, cos_add, sin_add, cos_pi_div_three]
  linear_combination sin_sq_add_cos_sq t

-- The forward solution is unique, including when the two axis ratios coincide.
example (t u : ℝ) : Link (2 / 1) (2 / 1) t u ↔ u = t + π / 3 := by
  have h : (1 : ℝ) < 2 / 1 := by simp
  obtain ⟨F, _, _, _, hF⟩ := exists_step h h
  rw [hF t u, ← (hF t _).mp (circle_link t)]

-- The contact parameter advances by a fixed angle, and the length derivative vanishes.
example (t : ℝ) : HasDerivAt (fun s => spanLength 2 2 1 1 s (s + π / 3)) 0 t := by
  have hspeed (s : ℝ) : causticSpeed 1 1 s = 1 := by
    simp [causticSpeed, sin_sq_add_cos_sq]
  have hd := hasDerivAt_spanLength (a := 2) (b := 2) (A := 1) (B := 1)
    zero_lt_one one_lt_two zero_lt_one one_lt_two rfl
    ((hasDerivAt_id' t).add_const (π / 3)) (circle_link t)
  simpa [hspeed] using hd

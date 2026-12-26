/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.StrictIntervalMajorants
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Terminal plateaus, an endpoint jump, and small terminal increases -/

open Real Set

namespace StrictIntervalMajorantsTest

-- A terminal plateau cannot be left untouched by a strict majorant that starts at zero.
example : ¬ ∃ g : ℝ → ℝ, StrictMonoOn g (Icc 0 1) ∧ g 0 = 0 ∧ g 1 = 0 ∧
    ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x := by
  intro H
  have h := (exists_strictMonoOn_majorant_iff_endpoint (f := fun _ ↦ (0 : ℝ))
    zero_lt_one monotoneOn_const).mp H
  exact lt_irrefl (0 : ℝ) (h.2 0 (by norm_num))

-- A function constant up to its final jump can nevertheless keep both endpoint values.
private noncomputable def jump (x : ℝ) : ℝ := if x < 1 then 2 else 5

private theorem jump_mono : Monotone jump := by
  intro x y hxy
  unfold jump
  split_ifs <;> linarith

example : ∃ g : ℝ → ℝ, StrictMonoOn g (Icc 0 1) ∧ g 0 = 2 ∧ g 1 = 5 ∧
    ∀ x ∈ Icc 0 1, jump x ≤ g x := by
  have H := (exists_strictMonoOn_majorant_iff_endpoint (f := jump) (c := 5) zero_lt_one
    (jump_mono.monotoneOn _)).2 ⟨by norm_num [jump], fun x hx ↦ by simp [jump, hx.2]; norm_num⟩
  simpa [jump] using H

-- An endpoint below the original endpoint is impossible even without a plateau.
example : ¬ ∃ g : ℝ → ℝ, StrictMonoOn g (Icc 0 2) ∧ g 0 = 0 ∧ g 2 = 1 ∧
    ∀ x ∈ Icc 0 2, x ≤ g x := by
  intro H
  have h := (exists_strictMonoOn_majorant_iff_endpoint (f := id) (c := 1)
    (by norm_num : (0 : ℝ) < 2) (monotone_id.monotoneOn _)).mp H
  norm_num at h

-- A constant input has no strict increase of its own and can start arbitrarily close to one.
example (c ε : ℝ) (hc : c ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, StrictMonoOn g (Icc 0 1) ∧ g 0 = c ∧ g 1 ∈ Ioo c (min 1 (c + ε)) := by
  obtain ⟨g, hg, hr, h₀, _, he⟩ := exists_strictMonoOn_majorant_unitInterval
    (f := fun _ ↦ c) monotoneOn_const (fun _ _ ↦ hc) hε
  have hm := hg (a := 0) (b := 1) (by norm_num) (by norm_num) zero_lt_one
  exact ⟨g, hg, h₀, h₀ ▸ hm, lt_min (hr (by norm_num : (1 : ℝ) ∈ Icc 0 1)).2 (by linarith)⟩

end StrictIntervalMajorantsTest

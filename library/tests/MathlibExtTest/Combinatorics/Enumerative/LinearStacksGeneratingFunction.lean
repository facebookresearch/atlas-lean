/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.LinearStacksGeneratingFunction
import Mathlib.Tactic.Linarith

/-! # Tests for the generating functions of linear stacks -/

open ArcDiagram Asymptotics Filter
open WantedExt.Combinatorics.Enumerative.LinearStacksWanted

/-- The shift equals two for `m = 3`, including the empty reduced diagram. -/
example (n : ℕ) : reducedZigzagStackCount 3 n = linearStackCount 3 (n + 2) := by
  simpa only [show n + 3 - 1 = n + 2 by omega] using
    linearStack_generatingFunction.2.2.1 3 n (by decide)

/-- A diagram with two arcs meeting head to tail is linear but not zigzag. -/
example : linearStackCount 2 5 = 20 ∧ IsLinear 5 {(1, 3), (3, 5)} ∧
    ¬ IsZigzagStack 5 {(1, 3), (3, 5)} := by decide +kernel

/-- The growth interval for `m = 3` lies strictly between three and four. -/
example : ∃ γ ω : ℝ, 0 < γ ∧ 3 < ω ∧ ω < 4 ∧
    (fun n : ℕ => (linearStackCount 3 n : ℝ)) ~[atTop]
      (fun n => γ * ω ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨γ, ω, hg, hw, ht⟩ := linearStack_generatingFunction.2.2.2.2.2.2.2
  obtain ⟨hg₁, _⟩ := abs_le.mp hg
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp hw
  exact ⟨γ, ω, by linarith, by linarith, by linarith, ht⟩

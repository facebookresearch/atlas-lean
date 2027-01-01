/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HiddenBinarySuffixMemory
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (s t a b : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (st : s ≠ t) (ab : a ≠ b) :
    let emit := fun (u : ℝ) (x : Bool) => if x then u else 1 - u
    let step := fun (z : ℝ × ℝ) x => (z.1 * emit a x * (1-s) + z.2 * emit b x * (1-t),
      z.1 * emit a x * s + z.2 * emit b x * t)
    let P := fun h : List Bool => let z := h.foldl step (1/2, 1/2); z.1 + z.2
    ∀ k : ℕ, ∃ h : List Bool, h.length = k ∧ ∃ u v : List Bool,
      P ((u++h)++[true]) / P (u++h) ≠ P ((v++h)++[true]) / P (v++h) := by
  intro emit step P k; have h := (hidden_binary_suffix_memory s t a b (1/2) hs ht ha hb
    (by constructor <;> norm_num)).2.2
  by_contra! ok; apply (not_or.mpr ⟨ab, st⟩); apply h.mp; refine ⟨k, ?_⟩
  intro l hl u v; convert ok l hl u v using 1 <;> norm_num [P, step, emit]

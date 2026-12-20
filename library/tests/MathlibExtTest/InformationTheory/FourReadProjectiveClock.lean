/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourReadProjectiveClock
import Mathlib.Tactic

/-! # Global affine clock units from local projective shapes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §4.2, Theorem 4.17, p. 93. Vadhan studies walks producing
ordered observations. The identifiability result for overlapping projective clock readings is
local. -/

namespace FourReadProjectiveClockTest
open MathlibExt.InformationTheory.FourReadProjectiveClock

example : shape (fun i ↦ (i:ℝ)+1) 7 = 3/4 := by norm_num [shape]

/-- The unboundedness of the second trace cannot be dropped: `n + 1` and the bounded trace
`1 - 1/(n + 2) = (n + 1)/(n + 2)`, a fractional-linear image of it, are positive, strictly
increasing and agree on every four-tick shape, yet no affine map relates them. -/
example :
    (∀ n : ℕ, 0 < 1 - 1 / ((n : ℝ) + 2)) ∧ StrictMono (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) ∧
    (∀ i, shape (fun n : ℕ ↦ (n : ℝ) + 1) i = shape (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) i) ∧
    ¬ ∃ a b : ℝ, ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) = a * ((n : ℝ) + 1) + b := by
  refine ⟨fun n ↦ ?_, fun m n h ↦ ?_, fun i ↦ ?_, ?_⟩
  · have : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    linarith
  · have : (m : ℝ) < n := by exact_mod_cast h
    simp only
    gcongr
  · have h2 : (i : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (i : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (i : ℝ) + 4 ≠ 0 := by positivity
    have h5 : (i : ℝ) + 5 ≠ 0 := by positivity
    simp only [shape]
    push_cast
    rw [show (i : ℝ) + 1 + 2 = i + 3 by ring, show (i : ℝ) + 2 + 2 = i + 4 by ring,
      show (i : ℝ) + 3 + 2 = i + 5 by ring]
    field_simp
    ring
  · rintro ⟨a, b, h⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    norm_num at h0 h1 h2
    linarith

end FourReadProjectiveClockTest

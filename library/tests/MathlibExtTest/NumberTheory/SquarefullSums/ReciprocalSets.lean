/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.ReciprocalSets

/-!
# Tests of the finite-label argument
-/

open MathlibExt.NumberTheory.SquarefullSums

open Finset

example : ¬Rich {0} := by
  intro h
  obtain ⟨s, hs, he⟩ := h 0
  have hz : ∑ q ∈ s, (q : ℝ)⁻¹ = 0 :=
    sum_eq_zero fun q hq => by rw [show q = 0 from hs hq]; simp
  exact he.ne hz.symm

example (S : Set ℕ) (h : Rich S) (f : ℕ → Bool) :
    ∃ b, Rich {q ∈ S | f q = b} := by
  by_contra! hn
  apply exceptional_not_rich S f
  simpa [hn] using h

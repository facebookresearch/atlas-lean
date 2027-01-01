/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.AvoidingSparsePrimes
import Mathlib.Tactic.Positivity

/-!
# Tests for avoiding a prescribed split prime
-/

open MathlibExt.NumberTheory.SquarefullSums

open NumberField Finset

variable {p q : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

example (hp : p ≠ 2) (hq : Split p q) :
    ∃ I : away p (𝓞 K), slope E.coord I = 1 ∧ ¬q ∣ Ideal.absNorm (I : Ideal (𝓞 K)) := by
  have h : ¬Rich {q} := by
    intro hr
    obtain ⟨s, hs, he⟩ := hr ((q : ℝ)⁻¹)
    have hsub : s ⊆ {q} := coe_subset.mp (by simpa using hs)
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (i : ℝ)⁻¹) hsub
      (fun _ _ _ => by positivity)
    exact he.not_ge (by simpa using hle)
  obtain ⟨I, -, hi, -, hq'⟩ := E.avoiding_principal hp (by simpa using hq) h
  exact ⟨I, hi, hq' q rfl⟩

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.SplitDivisors

/-!
# Tests for the split divisor count
-/

open MathlibExt.NumberTheory.SquarefullSums

open NumberField Finset

variable {p q : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

example (hq : Split p q) (a : ℕ × ℕ) (hn : E.point a ≠ 0) (h : q ∣ a.1 ^ 2 + p * a.2 ^ 2) :
    ((E.pair q).1 : Ideal (𝓞 K)) ∣ E.point a ∨ ((E.pair q).2 : Ideal (𝓞 K)) ∣ E.point a :=
  E.split_dvd hq _ hn (by rwa [E.norm_point])

include E in
example : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (s : Finset (ℕ × ℕ)),
    (∀ a ∈ s, 0 < a.1 ^ 2 + p * a.2 ^ 2 ∧ a.1 ^ 2 + p * a.2 ^ 2 ≤ N) →
    ∀ q, Split p q → (#{a ∈ s | q ∣ a.1 ^ 2 + p * a.2 ^ 2} : ℝ) ≤ C * N / q := by
  obtain ⟨C, hc, h⟩ := E.count_split_divisors
  refine ⟨C, hc, fun N s hs q hq => ?_⟩
  simp only [E.norm_point] at h
  refine h N s (fun a ha => ⟨?_, (hs a ha).2⟩) q hq
  intro h0
  exact (hs a ha).1.ne' (by rw [← E.norm_point, h0, map_zero])

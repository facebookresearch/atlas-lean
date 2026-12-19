/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Padics.Strassmann

-- Strassmann's theorem makes the zero set of a nonzero five-adic power series finite.
example [Fact (Nat.Prime 5)] (b : ℕ → ℚ_[5])
    (hb : Filter.Tendsto b Filter.cofinite (nhds 0)) (hne : b ≠ 0) :
    {y : ℚ_[5] | ‖y‖ ≤ 1 ∧ ∑' m, b m * y ^ m = 0}.Finite :=
  Padic.strassmann 5 b hb hne

-- A strictly dominant constant coefficient rules out any zero, not merely infinitely many.
example {p : ℕ} [Fact p.Prime] (b : ℕ → ℚ_[p]) (hb : Filter.Tendsto b Filter.cofinite (nhds 0))
    (h₀ : b 0 ≠ 0) (h : ∀ n > 0, ‖b n‖ < ‖b 0‖) :
    {x : ℚ_[p] | ‖x‖ ≤ 1 ∧ ∑' n, b n * x ^ n = 0} = ∅ := by
  have hc := Padic.strassmann_zero_bound p 0 b hb h₀ (fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact le_rfl
    · exact (h n hn).le) h
  simpa using hc

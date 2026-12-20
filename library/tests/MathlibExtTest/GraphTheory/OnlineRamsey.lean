/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.GraphTheory.OnlineRamsey

/-!
# Online Ramsey numbers

The small cliques illustrate why the exponential bound is only asserted eventually.
-/

namespace MathlibExtTest.GraphTheory.OnlineRamsey

open MathlibExt.GraphTheory.OnlineRamseyExponentialLowerBoundAIMCombinatoricsProblem54Wanted

private theorem oneVertex : BuilderForcesWithin 1 0 [] := by
  rw [BuilderForcesWithin]
  exact ⟨true, {0}, by simp, by simp⟩

private theorem oneMove : BuilderForcesWithin 2 1 [] := by
  rw [BuilderForcesWithin]
  refine Or.inr ⟨0, 1, by decide, by simp, fun b => ?_⟩
  rw [BuilderForcesWithin]
  refine ⟨b, {0, 1}, by decide, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_singleton, Prod.mk.injEq,
    Sym2.eq_iff]
  grind

private theorem tooFewMoves : ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ,
    (k : ℝ) < (Real.sqrt 2 + ε) ^ n → ¬ BuilderForcesWithin n k [] := by
  obtain ⟨ε, hε, n₀, h⟩ := onlineRamseyExceedsSqrtTwoPower_holds
  exact ⟨ε, hε, n₀, fun n hn k hk hf => hk.not_ge (h n hn k hf)⟩

end MathlibExtTest.GraphTheory.OnlineRamsey

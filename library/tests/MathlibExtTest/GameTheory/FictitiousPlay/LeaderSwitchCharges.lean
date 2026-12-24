/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FictitiousPlay.LeaderSwitchCharges
import Mathlib.Tactic

open MathlibExt.GameTheory.FictitiousPlay MathlibExt.GameTheory.FictitiousPlay.LeaderSwitchCharges

-- One round of any play: each leader advantage is nonnegative.
example {I J : Type*} {A : Matrix I J ℝ} {U : ℕ → J → ℝ} {V : ℕ → I → ℝ} {r : ℕ → I}
    {c : ℕ → J} {H : ℕ} (play : IsRobinsonPlayUpTo A U V r c H) (t : ℕ) (ht : t < H) :
    0 ≤ V (t + 1) (r (t + 1)) - V (t + 1) (r t) ∧ 0 ≤ U (t + 1) (c t) - U (t + 1) (c (t + 1)) :=
  ⟨(increment play t ht).2.1, (increment play t ht).2.2.1⟩

-- With payoffs in [-2, 3], the gap grows by at most 5 per round with a change of action.
example {I J : Type*} [DecidableEq I] [DecidableEq J] {A : Matrix I J ℝ} {U : ℕ → J → ℝ}
    {V : ℕ → I → ℝ} {r : ℕ → I} {c : ℕ → J} {H : ℕ} (play : IsRobinsonPlayUpTo A U V r c H)
    (box : ∀ i j, A i j ∈ Set.Icc (-2 : ℝ) 3) :
    V H (r H) - U H (c H) - (V 0 (r 0) - U 0 (c 0)) ≤
      ((Finset.range H).filter fun t => r (t + 1) ≠ r t ∨ c (t + 1) ≠ c t).card * (3 - (-2)) :=
  (horizon play (-2) 3 box H le_rfl).2.2

-- Both players switch at the same round: that round is counted once in the bound.
example : ((Finset.range 2).filter fun t =>
    (if t + 1 < 1 then 0 else 1 : ℕ) ≠ (if t < 1 then 0 else 1) ∨
      (if t + 1 < 1 then 5 else 7 : ℕ) ≠ (if t < 1 then 5 else 7)).card = 1 := by
  decide

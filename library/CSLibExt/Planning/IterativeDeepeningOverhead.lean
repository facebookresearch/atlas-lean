/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.IterativeDeepening
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-!
# The overhead of iterative deepening is a constant factor

`IterativeDeepening.search_of_minimum_depth` bounds the number `N` of nodes that iterative
deepening generates, with at most `b` actions per state and minimum solution depth `d`, by
`S = ∑ i ∈ range (d + 1), (d + 1 - i) * b ^ i`. This file computes that sum in closed form,

  `(b - 1) ^ 2 * S + (d + 2) * b = b ^ (d + 2) + d + 1` (in `ℤ`, for every `b`;
  `budget_closed_form`),

and deduces (`search_overhead_le`) that `(b - 1) ^ 2 * N + (d + 2) * b ≤ b ^ (d + 2) + d + 1`,
hence `N ≤ (b / (b - 1)) ^ 2 * b ^ d` for `b ≥ 2`. For `b = 2` this is `4 * 2 ^ d`, against
`2 ^ (d + 1) - 1` nodes in one full tree of depth `d`. For `b = 1` the bound is
`(d + 1) (d + 2) / 2`, quadratic in `d`, which is why the second bound assumes `b ≥ 2`.

## Implementation notes

The closed form is proved by induction on `d`: the sum at `d + 1` is the sum at `d` plus
`∑ i ∈ range (d + 2), b ^ i` (`sum_weighted_pow_succ`, from `IterativeDeepening.lean`, where
it is the step of the proof of the budget formula), and
`(b - 1) * ∑ i ∈ range n, b ^ i = b ^ n - 1` (`mul_geom_sum`).

## References

* Richard E. Korf, *Depth-first iterative-deepening: an optimal admissible tree search*,
  Artificial Intelligence 27 (1985), 97–109 (not read; unverified), as background.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Planning.DeterministicSearch

namespace IterativeDeepening

open Finset

-- Closed form of main's generated-node budget: for every `b`,
-- `(b - 1) ^ 2 * ∑ i ≤ d, (d + 1 - i) b ^ i + (d + 2) b = b ^ (d + 2) + d + 1` in `ℤ`.
theorem budget_closed_form (b d : ℕ) :
    ((b : ℤ) - 1) ^ 2 * ((∑ i ∈ range (d + 1), (d + 1 - i) * b ^ i : ℕ) : ℤ) + (d + 2) * b =
      (b : ℤ) ^ (d + 2) + d + 1 := by
  induction d with
  | zero => simp; ring
  | succ d ih =>
    rw [sum_weighted_pow_succ, Nat.cast_add]
    have hg := mul_geom_sum (b : ℤ) (d + 1 + 1)
    push_cast at ih hg ⊢
    linear_combination ih + ((b : ℤ) - 1) * hg

variable {State : Type*} (P : Problem State)

/-- **The overhead of iterative deepening is a constant factor.** Consider a deterministic search
problem with an initial state and a goal test, in which every state has at most $b$ applicable
actions, listed in a fixed order, and suppose that a shortest solution from the initial state
has $d$ actions. Run iterative deepening up to a depth cap of at least $d$: depth-first searches
limited to $0, 1, 2, \dots$ actions, each restarted at the initial state and stopped at the first
goal, until a search succeeds. Let $N$ be the number of nodes it generates, each search's root
included. Then:

1. $(b-1)^2 N + (d+2)\, b \le b^{d+2} + d + 1$;
2. if $b \ge 2$, then $N \le \bigl(b/(b-1)\bigr)^2 b^d$.

Source: derived here. Background: Richard E. Korf, *Depth-first iterative-deepening: an optimal
admissible tree search*, Artificial Intelligence 27 (1985), 97–109 (not read; unverified). -/
theorem search_overhead_le (actions : ∀ s, FinEnum (P.Action s)) {b d cap : ℕ}
    (hbranch : ∀ s, (actions s).card ≤ b) (hcap : d ≤ cap)
    (q : P.Solution P.initial) (hq : q.1.length = d)
    (hmin : ∀ r : P.Solution P.initial, d ≤ r.1.length) :
    ((b : ℤ) - 1) ^ 2 * (search P actions cap).2 + (d + 2) * b ≤ (b : ℤ) ^ (d + 2) + d + 1 ∧
      (2 ≤ b → ((search P actions cap).2 : ℝ) ≤ ((b : ℝ) / (b - 1)) ^ 2 * (b : ℝ) ^ d) := by
  obtain ⟨-, -, -, hN⟩ := search_of_minimum_depth P actions hbranch hcap q hq hmin
  set N := (search P actions cap).2
  have hc := budget_closed_form b d
  have hNS : (N : ℤ) ≤ ((∑ i ∈ range (d + 1), (d + 1 - i) * b ^ i : ℕ) : ℤ) := by
    exact_mod_cast hN
  have h1 : ((b : ℤ) - 1) ^ 2 * N + (d + 2) * b ≤ (b : ℤ) ^ (d + 2) + d + 1 := by
    have := mul_le_mul_of_nonneg_left hNS (sq_nonneg ((b : ℤ) - 1))
    linarith
  refine ⟨h1, fun hb => ?_⟩
  -- `(d + 2) b ≥ d + 1`, so `(b - 1) ^ 2 N ≤ b ^ (d + 2)`
  have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have h2 : ((b : ℤ) - 1) ^ 2 * N ≤ (b : ℤ) ^ (d + 2) := by
    have hd : (0 : ℤ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have h2r : ((b : ℝ) - 1) ^ 2 * N ≤ (b : ℝ) ^ (d + 2) := by
    have := (Int.cast_le (R := ℝ)).2 h2
    push_cast at this
    exact this
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < ((b : ℝ) - 1) ^ 2 := by nlinarith
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpos]
  calc (N : ℝ) * ((b : ℝ) - 1) ^ 2 = ((b : ℝ) - 1) ^ 2 * N := by ring
    _ ≤ (b : ℝ) ^ (d + 2) := h2r
    _ = (b : ℝ) ^ 2 * (b : ℝ) ^ d := by ring

end IterativeDeepening

end Cslib.Planning.DeterministicSearch

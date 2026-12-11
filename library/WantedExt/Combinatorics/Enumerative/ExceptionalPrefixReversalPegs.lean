/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Order.Minimal
public import MathlibExt.Combinatorics.Enumerative.PegReversals

@[expose] public section

namespace ReversalPattern

/-- **Exceptional prefix-reversal pegs.** For every radius `k`, put `n = k + 2` and
`t = n / 2` (integer division). In one-based notation, the theta peg lists
`n, n - 2, …` down to the last value greater than `1`, then `1`, then the remaining
values in increasing order. Its only non-dot mark is at the entry `1`.
The lambda peg for even `n` interleaves `t + 1, …, n` with `t, …, 1` in that order.
For odd `n` it starts with `t + 1` and interleaves `t + 2, …, n` with `t, …, 1`
afterward. Only its first entry is marked. Both non-dot marks are positive for
even `n` and negative for odd `n`.

Both pegs are minimal among the clean compact pegs outside the decorated
prefix-reversal ball of radius `k`, and each has prefix-reversal distance exactly
`n`: it lies in the ball of radius `n` but not the ball of radius `n - 1`. The peg
pattern order is the one in which a dot in the smaller peg can match any mark.
No classification of the other minimal exclusions is asserted.

Source: Giulio Cerbai and Luca Ferrari, *Permutation patterns in genome rearrangement
problems: the reversal model*, Discrete Applied Mathematics 279 (2020), 34–48,
https://doi.org/10.1016/j.dam.2019.10.012. Theorem 3.5 in arXiv:1903.08774v1.
The peg order follows the example in Section 2.1. -/
public theorem_wanted exceptional_prefix_reversal_pegs (k : ℕ) :
    let n := k + 2
    let t := n / 2
    let even := n % 2 = 0
    let sign : SignType := if even then 1 else -1
    let thetaValues := (List.range t).map (fun i => n - 2 * i) ++ [1] ++
      if even then (List.range (t - 1)).map (fun i => 2 * i + 3)
      else (List.range t).map (fun i => 2 * i + 2)
    let thetaMarks := List.replicate t 0 ++ [sign] ++ List.replicate (n - (t + 1)) 0
    let lambdaValues :=
      if even then (List.range t).flatMap (fun i => [t + 1 + i, t - i])
      else (t + 1) :: (List.range t).flatMap (fun i => [t + 2 + i, t - i])
    let lambdaMarks := sign :: List.replicate (n - 1) 0
    let realizes (values : List ℕ) (marks : List SignType) : Prop :=
      ∃ (σ : Equiv.Perm (Fin n)) (mark : Fin n → SignType),
        List.ofFn (fun i => (σ i).val + 1) = values ∧ List.ofFn mark = marks ∧
          let p : Peg := ⟨n, σ, mark⟩
          Minimal (fun q : Peg => q.Clean ∧ ¬ q.InBall .initial k) p ∧
            p.InBall .initial n ∧ ¬ p.InBall .initial (n - 1)
    realizes thetaValues thetaMarks ∧ realizes lambdaValues lambdaMarks

end ReversalPattern

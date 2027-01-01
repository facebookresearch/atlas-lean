/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.LindleyWorkload
import Mathlib.Tactic.NormNum

/-!
# The Lindley workload started from zero: tests

The workload for the increments `3, -5`, and then `1` from there on, is `0, 3, 0` at
`n = 0, 1, 2`; the workload for the constant increment `1` is `n` at every `n`; and a queue with
arrivals at the times `0, 1, 2, …` and service time `2` starts serving customer `n` at time
`2 * n`, so its waiting times are the workload for the increment `2 - 1`. The proofs unfold
`lindleyWorkload` only through `lindleyWorkload_zero` and `lindleyWorkload_succ`.
-/

set_option autoImplicit false

namespace ProbabilityTheory

example : lindleyWorkload (fun k => if k = 0 then 3 else if k = 1 then -5 else 1) 0 = 0 :=
  lindleyWorkload_zero _

example : lindleyWorkload (fun k => if k = 0 then 3 else if k = 1 then -5 else 1) 1 = 3 := by
  rw [lindleyWorkload_succ, lindleyWorkload_zero]
  norm_num

example : lindleyWorkload (fun k => if k = 0 then 3 else if k = 1 then -5 else 1) 2 = 0 := by
  rw [lindleyWorkload_succ, lindleyWorkload_succ, lindleyWorkload_zero]
  norm_num

example (n : ℕ) : lindleyWorkload (fun _ => 1) n = n := by
  induction n with
  | zero => rw [lindleyWorkload_zero, Nat.cast_zero]
  | succ n ih =>
    rw [lindleyWorkload_succ, ih, Nat.cast_succ]
    exact max_eq_right (by positivity)

example (n : ℕ) :
    (2 * n : ℝ) - n = lindleyWorkload (fun k => (fun _ => (2 : ℝ)) k - (fun _ => (1 : ℝ)) k) n :=
  start_sub_arrival_eq_lindleyWorkload (fun _ => 2) (fun _ => 1) (fun k => k) (fun k => 2 * k)
    (fun k => by push_cast; ring) (by norm_num)
    (fun k => by push_cast; rw [max_eq_right (by linarith)]; ring) n

end ProbabilityTheory

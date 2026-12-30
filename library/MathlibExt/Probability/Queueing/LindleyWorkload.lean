/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.TimeSeries.ReflectedWalk
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Lindley workload started from zero

For real increments `x 0, x 1, …`, the Lindley workload started from zero is the sequence
`w 0 = 0`, `w (n + 1) = max 0 (w n + x n)`. Its value at `n` is
`ProbabilityTheory.ReflectedWalk.endpoint` of the first `n` increments, the existing fold of the
same recursion over a finite list, so this file adds only the sequence, its recursion and its
reading as the waiting times in a single-server queue that serves customers in arrival order.

Indices start at `0` here, for customers as for increments: customer `n` is the source's customer
`n + 1`, and `x n` is the source's increment `x_{n+1}`.

## References

* Onno Boxma, Offer Kella and Michel Mandjes, *On fluctuation-theoretic decompositions via
  Lindley-type recursions*, Stochastic Processes and their Applications 165 (2023), 316–336,
  doi:10.1016/j.spa.2023.09.004 (not read; unverified); read in
  [arXiv:2212.01811v1](https://arxiv.org/abs/2212.01811v1): §3, recursion (14) with its queue
  interpretation and the Lindley recursion (15), p. 7.
-/

public section

namespace ProbabilityTheory

open ReflectedWalk

/-- **Lindley workload started from zero.** For real increments $x_0, x_1, x_2, \ldots$, the
Lindley workload started from zero is the sequence $(w_n)_{n \ge 0}$ with $w_0 = 0$ and
$w_{n+1} = \max\{0, w_n + x_n\}$ for each $n \ge 0$, so $w_n$ depends only on the first $n$
increments $x_0, \ldots, x_{n-1}$ (on none when $n = 0$). The increments are indexed from $0$:
the source's $x_1, x_2, \ldots$ are $x_0, x_1, \ldots$ here, so its $x_{n+1}$ is $x_n$ here,
while $w_n$ keeps its index.

Source: Boxma, Kella and Mandjes, *On fluctuation-theoretic decompositions via Lindley-type
recursions*, §3, (15) (p. 7 of arXiv:2212.01811v1). -/
def lindleyWorkload (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  endpoint ((List.range n).map x)

/-- **The Lindley workload as a reflected-walk endpoint.** For real increments
$x_0, x_1, \ldots$ and every $n \ge 0$, the Lindley workload $w_n$ started from zero is the
endpoint of the reflected walk (`ReflectedWalk.endpoint`), which starts at $0$ and maps $q$ to
$\max\{0, q + z\}$ at each entry $z$, run over the list $x_0, \ldots, x_{n-1}$ of the first $n$
increments (the empty list when $n = 0$).

Source: derived here. -/
theorem lindleyWorkload_eq_endpoint (x : ℕ → ℝ) (n : ℕ) :
    lindleyWorkload x n = endpoint ((List.range n).map x) := by
  rw [lindleyWorkload]

/-- **The Lindley workload starts at zero.** For all real increments $x_0, x_1, \ldots$, the
Lindley workload started from zero has $w_0 = 0$.

Source: Boxma, Kella and Mandjes, *On fluctuation-theoretic decompositions via Lindley-type
recursions*, §3, (15) (p. 7 of arXiv:2212.01811v1). -/
@[simp] theorem lindleyWorkload_zero (x : ℕ → ℝ) : lindleyWorkload x 0 = 0 := by
  rw [lindleyWorkload_eq_endpoint, List.range_zero, List.map_nil, endpoint_nil]

/-- **The Lindley recursion.** For all real increments $x_0, x_1, \ldots$ and every $n \ge 0$,
the Lindley workload started from zero satisfies $w_{n+1} = \max\{0, w_n + x_n\}$.

Source: Boxma, Kella and Mandjes, *On fluctuation-theoretic decompositions via Lindley-type
recursions*, §3, (15) (p. 7 of arXiv:2212.01811v1), whose $x_{n+1}$ is $x_n$ here. -/
theorem lindleyWorkload_succ (x : ℕ → ℝ) (n : ℕ) :
    lindleyWorkload x (n + 1) = max 0 (lindleyWorkload x n + x n) := by
  rw [lindleyWorkload_eq_endpoint, lindleyWorkload_eq_endpoint, List.range_succ, List.map_append,
    List.map_singleton, endpoint_concat]

/-- **Waiting times in a single-server queue.** Number the customers of a single-server queue
$0, 1, 2, \ldots$ and serve them in the order of their numbering, which is their arrival order
when the gaps $v_k$ below are nonnegative. Let customer $k$ arrive at time $a_k$, have service
time $u_k$ and start service at time $s_k$, and let $v_k$ be the time from the arrival of
customer $k$ to that of customer $k + 1$, so that $a_{k+1} = a_k + v_k$. Suppose the first
customer finds the server idle, $s_0 = a_0$, and each later customer starts service when it has
arrived and the previous customer has left, $s_{k+1} = \max\{a_{k+1}, s_k + u_k\}$. Then for
every $n \ge 0$ the waiting time $s_n - a_n$ of customer $n$ is $w_n$, the Lindley workload
started from zero of the increments $x_k = u_k - v_k$. The real numbers $u_k$ and $v_k$ need no
sign condition.

Source: Boxma, Kella and Mandjes, *On fluctuation-theoretic decompositions via Lindley-type
recursions*, §3, the queue interpretation of (14) and the waiting times in (15) (p. 7 of
arXiv:2212.01811v1), stated there for nonnegative service and interarrival times, whose customer
$n + 1$ is customer $n$ here; the identity for arbitrary real $u_k$ and $v_k$ is derived here. -/
theorem start_sub_arrival_eq_lindleyWorkload (u v arrival start : ℕ → ℝ)
    (h_arrival : ∀ k, arrival (k + 1) = arrival k + v k)
    (h_start_zero : start 0 = arrival 0)
    (h_start : ∀ k, start (k + 1) = max (arrival (k + 1)) (start k + u k)) (n : ℕ) :
    start n - arrival n = lindleyWorkload (fun k => u k - v k) n := by
  induction n with
  | zero => rw [h_start_zero, sub_self, lindleyWorkload_zero]
  | succ n ih =>
    have key : start (n + 1) - arrival (n + 1) =
        max 0 (start n - arrival n + (u n - v n)) := by
      rw [h_start, h_arrival]
      rcases le_total (arrival n + v n) (start n + u n) with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]
        ring
      · rw [max_eq_left h, max_eq_left (by linarith)]
        ring
    rw [key, ih, lindleyWorkload_succ]

end ProbabilityTheory

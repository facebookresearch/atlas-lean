/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.WalkSummation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Return probabilities and finite ball volume -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] (o : V)

/-- **Conservation of walk mass.** On a locally finite graph without isolated vertices, the
$n$-step probabilities from a vertex sum to one on its closed walk ball of radius $n$.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem walk_sum_one (hd : ∀ x, 0 < G.degree x) (n : ℕ) :
    ∑ x ∈ closedWalkBall G o n, walkProb G o n x = 1 := by
  have havg (x : V) : (∑ _y ∈ G.neighborFinset x, (1 : ℝ) / G.degree x) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, (hd x).ne']
  induction n with
  | zero => simp [closedWalkBall, walkProb]
  | succ n ih => simpa only [mul_one, havg, ih] using walk_sum_step G o n (fun _ => 1)

/-- **Splitting a return walk.** On a locally finite regular graph, summing products of the
$i$-step and $j$-step endpoint probabilities gives the $(i+j)$-step return probability.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem sum_walk_mul_walk {d : ℕ} (hreg : G.IsRegularOfDegree d) (i j : ℕ) :
    ∑ x ∈ closedWalkBall G o i, walkProb G o i x * walkProb G o j x =
      walkProb G o (i + j) o := by
  induction i generalizing j with
  | zero => simp [closedWalkBall, walkProb]
  | succ i ih =>
    have havg (x : V) : (∑ y ∈ G.neighborFinset x, walkProb G o j y / G.degree x) =
        walkProb G o (j + 1) x := by
      rw [walkProb]
      exact Finset.sum_congr rfl fun y _ => by rw [hreg x, hreg y]
    rw [walk_sum_step]
    simp only [havg, ih, Nat.succ_add, Nat.add_succ]

/-- **Even returns control ball volume.** In a locally finite regular graph of positive degree,
the $2n$-step return probability times the volume of the closed walk ball of radius $n$
is at least one.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem one_le_walk_return_mul_volume {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    (n : ℕ) : 1 ≤ walkProb G o (2 * n) o * (closedWalkBall G o n).card := by
  have hmass := walk_sum_one G o (fun x => (hreg x).symm ▸ hd) n
  have hc := (closedWalkBall G o n).sum_mul_sq_le_sq_mul_sq (walkProb G o n) (fun _ => (1 : ℝ))
  simpa only [mul_one, hmass, one_pow, sq, sum_walk_mul_walk G o hreg, Finset.sum_const,
    nsmul_eq_mul, two_mul] using hc

end MathlibExt.Probability.PercolationLocality

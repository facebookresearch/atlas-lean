/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ClosedWalkBall
public import MathlibExt.Probability.PercolationLocality.WalkKernel
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! # Finite summation for simple random walk -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] (o : V)

private theorem adj_mem_next {n : ℕ} {x y : V} (hx : x ∈ closedWalkBall G o n)
    (h : G.Adj x y) : y ∈ closedWalkBall G o (n + 1) :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, (G.mem_neighborFinset x y).mpr h⟩)

private theorem walk_zero_outside (n : ℕ) (y : V) (hy : y ∉ closedWalkBall G o n) :
    walkProb G o n y = 0 := by
  induction n generalizing y with
  | zero =>
    have hne : y ≠ o := fun h => hy (Finset.mem_singleton.mpr h)
    simp [walkProb, hne]
  | succ n ih =>
    apply Finset.sum_eq_zero
    intro x hx
    have hxy := ((G.mem_neighborFinset y x).mp hx).symm
    rw [ih x (fun h => hy (adj_mem_next G o h hxy)), zero_div]

/-- **One-step expectation.** For a locally finite graph, integrating a test function at time
$n+1$ is the same as integrating its one-step neighbour average at time $n$. At an isolated
vertex the average is zero.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem walk_sum_step (n : ℕ) (f : V → ℝ) :
    ∑ y ∈ closedWalkBall G o (n + 1), walkProb G o (n + 1) y * f y =
      ∑ x ∈ closedWalkBall G o n,
        walkProb G o n x * (∑ y ∈ G.neighborFinset x, f y / G.degree x) := by
  calc _ = ∑ y ∈ closedWalkBall G o (n + 1),
        ∑ x ∈ G.neighborFinset y ∩ closedWalkBall G o n, walkProb G o n x / G.degree x * f y := by
          apply Finset.sum_congr rfl
          intro y _
          rw [walkProb, Finset.sum_mul]
          symm
          apply Finset.sum_subset Finset.inter_subset_left
          intro x hx h
          have hout : x ∉ closedWalkBall G o n := fun h' => h (Finset.mem_inter.mpr ⟨hx, h'⟩)
          rw [walk_zero_outside G o n x hout, zero_div, zero_mul]
    _ = ∑ x ∈ closedWalkBall G o n,
        ∑ y ∈ G.neighborFinset x, walkProb G o n x / G.degree x * f y := by
          apply Finset.sum_comm'
          intro y x
          simp only [Finset.mem_inter, G.mem_neighborFinset]
          constructor
          · rintro ⟨_, h, hx⟩; exact ⟨h.symm, hx⟩
          · rintro ⟨h, hx⟩; exact ⟨adj_mem_next G o hx h, h.symm, hx⟩
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring

end MathlibExt.Probability.PercolationLocality

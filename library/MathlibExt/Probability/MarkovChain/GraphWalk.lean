/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary

/-! # The stationary degree law for simple random walk on a finite graph -/

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Simple random walk matrix.** From a vertex $x$ of positive degree, the walk chooses each
neighbor with probability $1/\deg(x)$ and assigns zero probability to all other vertices.
An isolated vertex has a zero row.

Source: Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§1.4, (1.13), p. 8](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=24).
The zero row is a convention, not a probability distribution. -/
@[expose] public noncomputable def simpleWalkMatrix : Matrix V V ℝ :=
  Matrix.of fun x y ↦ if G.Adj x y then (G.degree x : ℝ)⁻¹ else 0

/-- **Stochasticity and edge balance of the graph walk.** On a finite simple graph without
isolated vertices, the random walk matrix $P$ has nonnegative entries and rows of mass one,
and $\deg(x)P(x,y)=\deg(y)P(y,x)$ for all vertices $x,y$.

Source: Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§1.4, (1.13), p. 8](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=24) and
[§1.6, Example 1.21, p. 14](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=30). -/
public theorem simpleWalkMatrix_stochastic_balance [DecidableEq V] (hd : ∀ x, 0 < G.degree x) :
    G.simpleWalkMatrix ∈ rowStochastic ℝ V ∧
      ProbabilityTheory.IsDetailedBalance (fun x ↦ (G.degree x : ℝ)) G.simpleWalkMatrix := by
  refine ⟨mem_rowStochastic_iff_sum.2 ⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun i j ↦ ?_⟩
  · simp only [simpleWalkMatrix, of_apply]; split <;> positivity
  · have hcard : #(univ.filter (G.Adj i)) = G.degree i := by
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    simp [simpleWalkMatrix, sum_ite, hcard, nsmul_eq_mul, (Nat.cast_ne_zero.mpr (hd i).ne' :
      (G.degree i : ℝ) ≠ 0)]
  · by_cases h : G.Adj i j
    · simp [simpleWalkMatrix, h, h.symm, (hd i).ne', (hd j).ne']
    · simp [simpleWalkMatrix, h, show ¬ G.Adj j i from fun he ↦ h he.symm]

/-- **Stationary degree distribution for simple random walk.** In a nonempty finite simple
graph without isolated vertices, $\pi(x)=\deg(x)/(2|E|)$ is a probability distribution,
satisfies detailed balance for the random walk matrix $P$, and is stationary: $\pi P=\pi$.

Source: Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§1.5, Example 1.12, pp. 9–10](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=25)
and [§1.6, Example 1.21, p. 14](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=30). -/
public theorem simpleWalk_degree_stationary [Nonempty V]
    (hd : ∀ x, 0 < G.degree x) :
    let π := fun x ↦ (G.degree x : ℝ) / (2 * G.edgeFinset.card)
    (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1 ∧ ProbabilityTheory.IsDetailedBalance π G.simpleWalkMatrix ∧
      π ᵥ* G.simpleWalkMatrix = π := by
  classical
  intro π
  have hs : (∑ x, (G.degree x : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hpos : (0 : ℝ) < 2 * G.edgeFinset.card := hs ▸
    sum_pos (fun x _ ↦ Nat.cast_pos.mpr (hd x)) univ_nonempty
  obtain ⟨hP, hdeg⟩ := G.simpleWalkMatrix_stochastic_balance hd
  have hπ : ProbabilityTheory.IsDetailedBalance π G.simpleWalkMatrix := by
    intro i j
    simpa only [π, div_mul_eq_mul_div] using
      congrArg (· / (2 * (G.edgeFinset.card : ℝ))) (hdeg i j)
  refine ⟨fun x ↦ div_nonneg (Nat.cast_nonneg _) hpos.le, ?_, hπ, ?_⟩
  · change ∑ x, (G.degree x : ℝ) / _ = 1
    rw [← sum_div, hs, div_self hpos.ne']
  · ext j
    change ∑ x, π x * G.simpleWalkMatrix x j = π j
    simp_rw [hπ _ j]
    rw [← mul_sum, (mem_rowStochastic_iff_sum.1 hP).2 j, mul_one]

end SimpleGraph

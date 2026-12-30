/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.VertexTransitive
public import MathlibExt.Probability.PercolationLocality.ReturnRadius

/-! # Exponential volume growth from a bound on the return spectral radius -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

omit [DecidableEq V] in
private theorem regular_at (ht : G.IsVertexTransitive) (o : V) :
    G.IsRegularOfDegree (G.degree o) := by
  intro x
  obtain ⟨e, he⟩ := ht o x
  subst x
  exact e.degree_eq o

/-- **Spectral bound on closed-ball volume.** On a connected, locally finite, vertex-transitive
graph with at least two vertices, the cardinality of every radius-$n$ ball about $o$ times
$\rho(o)^{2n}$ is at least one, where $\rho(o)$ is the return spectral radius.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem one_le_radius_pow_mul_ball_volume [Nontrivial V] (hc : G.Connected)
    (ht : G.IsVertexTransitive) (o : V) (n : ℕ) :
    1 ≤ spectralRadius G o ^ (2 * n) * ({y | G.dist o y ≤ n} : Set V).ncard := by
  have hd (x : V) :=
    (G.degree_pos_iff_exists_adj x).mpr (hc.preconnected.exists_adj_of_nontrivial x)
  rw [← coe_closedWalkBall G hc, Set.ncard_coe_finset]
  exact (one_le_walk_return_mul_volume G o (regular_at G ht o) (hd o) n).trans
    (mul_le_mul_of_nonneg_right (even_return_le_spectralRadius_pow G o hd n) (Nat.cast_nonneg _))

/-- **Uniform exponential growth.** If the return spectral radius at $o$ in a connected,
locally finite, vertex-transitive graph with at least two vertices is at most $c>0$, then every
closed ball of radius $n$ about $o$ has at least $(1/c^2)^n$ vertices.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem ball_volume_ge_inv_sq_pow [Nontrivial V] (hc : G.Connected) (ht : G.IsVertexTransitive)
    (o : V) {c : ℝ} (hc₀ : 0 < c) (hρ : spectralRadius G o ≤ c) (n : ℕ) :
    (1 / c ^ 2) ^ n ≤ (({y | G.dist o y ≤ n} : Set V).ncard : ℝ) := by
  have hd (x : V) :=
    (G.degree_pos_iff_exists_adj x).mpr (hc.preconnected.exists_adj_of_nontrivial x)
  have h₀ := spectralRadius_nonneg G o hd
  rw [div_pow, one_pow, ← pow_mul, div_le_iff₀ (pow_pos hc₀ _), mul_comm]
  exact (one_le_radius_pow_mul_ball_volume G hc ht o n).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ hρ _) (Nat.cast_nonneg _))

end MathlibExt.Probability.PercolationLocality

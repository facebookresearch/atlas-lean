/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.Walk
import MathlibExt.GraphTheory.CayleyReturn.Growth
import MathlibExt.GraphTheory.CayleyReturn.Escape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A uniform escape bound for transient Cayley graphs

For transient regular Cayley graphs of positive degree, the word-ball estimates give a positive
lower bound on any common upper bound for the energy of a finite hitting probability over all
finite domains. Comparing with the escape estimate gives, for each degree `k > 1`, a constant
`C < 1` bounding the return probability of every transient regular Cayley graph of degree `k`.
-/

open Filter MathlibExt.GraphTheory.CayleyReturn

namespace MathlibExt.GraphTheory.AMR11Problem33Wanted

/--
**Uniform return-probability gap for transient Cayley graphs.** For every natural number
$k > 1$ there is a real number $C < 1$ such that for every group $G$ and every $k$-regular Cayley
graph $\Gamma$ on $G$ whose return probability is less than $1$, the return probability of
$\Gamma$ is at most $C$.

This follows from Tessera and Tointon, Corollary 1.3: there is a universal $c > 0$ such that
simple random walk on every connected, locally finite, vertex-transitive graph is recurrent or
escapes with probability at least $c$, so $C = 1 - c$ works for every $k$.

Source: Romain Tessera and Matthew Tointon, Sharp relations between
volume growth, isoperimetry and escape probability in vertex-transitive graphs, arXiv preprint
(2020, v2 2024), arXiv:2001.01467, https://arxiv.org/abs/2001.01467. Moved from
`OpenConjectures/GraphTheory/AMR11Problem33`.
-/
public theorem returnProbUniformGap_holds : AMR11Q33.returnProbUniformGap := by
  intro k hk
  have hk' : 0 < k := by omega
  obtain ⟨T,u,hT,hu,hvol⟩ := transient_growth
  let M := 4 * ((T:ℝ)^12 + 2 * (u:ℝ)^12)^2 * (2 * k)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨1 - 1/M, sub_lt_self _ (by positivity), ?_⟩
  intro G _ _ Γ hr
  have hl : 1 ≤ M * (1 - AMR11Q33.returnProb Γ) := by
    apply ge_of_tendsto (((avg_hit_tendsto Γ).const_sub 1).const_mul M)
    filter_upwards with n
    dsimp only [M]
    rw [mul_assoc _ (2 * (k:ℝ))]
    exact energy_lower (alphabet_steps Γ) hT hu (hvol Γ hk' hr) (hit_support Γ n)
      (hit_one Γ n) (hit_le Γ n) (hit_energy Γ hk' n)
  have h : 1/M ≤ 1 - AMR11Q33.returnProb Γ := (div_le_iff₀ hM).mpr (by rwa [mul_comm])
  linarith

end MathlibExt.GraphTheory.AMR11Problem33Wanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.PathIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Transport of finite-state path integrals

The transition law is specified *before* introducing velocities, by conditioning on the
first jump. The survival factor in state `i` is the exponential of the integral of `Qᵢᵢ`;
survival up to `r` times `Qᵢₗ(r) dr` is the law of a first jump to `l ≠ i`. The same law
works for absorbing states, and at a state of zero initial mass it requires no division by
that mass. Neither a forward equation nor a derivative of the joint CDF is process data.

Source: A. Miroshnikov and M. Steinrücken, arXiv:1609.08880v5, Appendix A, (A1)–(A2),
Proposition A.5 and the holding-time law (A.12). The independent right initial trace is
`tendsto_jointCDF_zero` (Proposition A.8). Published version: *Theoretical Population Biology*
118 (2017), 1–19, [doi:10.1016/j.tpb.2017.09.002](https://doi.org/10.1016/j.tpb.2017.09.002).
The appendix locators here refer to arXiv v5.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

namespace ProbabilityTheory.FiniteStatePath

/-- **Transport–forward system.** Let $X$ on the probability space $(\Omega,\mu)$ satisfy
`IsRegularMarkovJumpProcess μ X Q` on a nonempty finite state space. Its paths are almost surely
càdlàg, and its transitions obey the Markov and first-jump laws for the bounded continuous
conservative rate matrix $Q$. For signed velocities $v(i)$, let $F_k(t,x)$ be the joint
probability of state $k$ and a path integral at most $x$ componentwise. Suppose the vector $F$
is $K$-Lipschitz on $U=O\cap\{(t,x):t\ge0\}$ for an open set $O$ in the full space.
Thus $U$ is relatively open and may contain points at time zero.

At Lebesgue-almost every $(t,x)$ in $U$, every $F_k$ has a total derivative and satisfies

$$
\partial_t F_k(t,x)+\sum_j v_j(k)\,\partial_{x_j}F_k(t,x)
=\sum_i F_i(t,x)Q_{ik}(t).
$$

The right side is the net flow: arrivals from $i\ne k$ plus the diagonal outflow term
$F_k Q_{kk}$. The time-zero slice is Lebesgue-null; the right initial trace is the separate
theorem `tendsto_jointCDF_zero`.

Source: Miroshnikov–Steinrücken, arXiv:1609.08880v5, Appendix A, Proposition A.5, (A.2). -/
theorem_wanted jointCDF_transport {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : ℝ≥0 → Ω → Fin n}
    {Q : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ} (hX : IsRegularMarkovJumpProcess μ X Q)
    (v : Fin n → Fin d → ℝ) {U : Set (ℝ × (Fin d → ℝ))}
    (hU : ∃ O : Set (ℝ × (Fin d → ℝ)), IsOpen O ∧ U = O ∩ {z | 0 ≤ z.1})
    {K : ℝ≥0} (hLip : LipschitzOnWith K (jointCDF μ X v) U) :
    ∀ᵐ z ∂volume.restrict U, ∀ k, ∃ D : (ℝ × (Fin d → ℝ)) →L[ℝ] ℝ,
      HasFDerivAt (fun y ↦ jointCDF μ X v y k) D z ∧
      D (1, 0) + ∑ j, v k j * D (0, Pi.single j 1) =
        jointRateFlow μ X v Q z k

end ProbabilityTheory.FiniteStatePath

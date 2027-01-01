/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.QuasiMonteCarlo.StarDiscrepancy

/-!
# Uniform distribution and star discrepancy (wanted)

A sequence in `[0,1]^d` is uniformly distributed exactly when the star discrepancy of its first
`n` points tends to `0`.
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.Analysis.QuasiMonteCarlo

/-- **Uniform distribution and star discrepancy.** Let $d \ge 1$ and let $x_1, x_2, \dots$
(written `x 0, x 1, …`) be a sequence of points of $[0,1]^d$. The sequence is uniformly
distributed, that is,
$$\lim_{n\to\infty} \frac1n \#\{1 \le i \le n : x_i \in J\} = \lambda_d(J)$$
for every subinterval $J$ of $[0,1]^d$ (a product of intervals of any kind contained in
$[0,1]$, $\lambda_d$ being Lebesgue measure), if and only if the star discrepancy
$$D_n^*(x_1, \dots, x_n) = \sup_{a \in [0,1]^d} \left| \frac1n \#\{1 \le i \le n :
  x_i \in [0, a)\} - \prod_{j=1}^d a_j \right|,$$
with half-open anchored boxes $[0, a) = \prod_j [0, a_j)$, tends to $0$ as $n \to \infty$.

Sources: [H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods* (§2.1,
p. 17)][niederreiter1992random] (not read; unverified). -/
theorem_wanted isUniformlyDistributed_iff_tendsto_starDiscrepancy {d : ℕ} (hd : 1 ≤ d)
    {x : ℕ → Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    IsUniformlyDistributed x ↔
      Tendsto (fun N : ℕ => starDiscrepancy fun i : Fin N => x i) atTop (𝓝 0)

end MathlibExt.Analysis.QuasiMonteCarlo

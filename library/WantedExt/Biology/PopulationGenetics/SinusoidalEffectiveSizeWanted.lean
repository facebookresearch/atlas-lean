/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.VariableSFS
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Harmonic-mean effective size of a sinusoidal population

The roadmap's proof prerequisite is `integral_one_div_add_mul_cos_eq` in
`MathlibExt.Analysis.SpecialFunctions.IntegralInvAddMulCos`.
-/

public section

open Filter Topology
open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS (cumRate)

namespace WantedExt.Biology.PopulationGenetics

/-- **Harmonic-mean effective size of a sinusoidal population.** For real parameters $N > 0$,
$0 \le \varepsilon < 1$ and $\omega > 0$, let $x(t) = 1 + \varepsilon \sin(\omega t)$.
The size is $N x(t)$ at real time $t \ge 0$ before the present, measured in units of $N$
generations. Positivity of $N$ is retained for its interpretation as a population size.
For $\varepsilon > 0$, the claim attributed to Eriksson et al. is that the average coalescence rate
$A(T) = T^{-1} \int_0^T x(t)^{-1}\,dt$ tends to $1/\sqrt{1-\varepsilon^2}$ as $T \to \infty$,
and the effective size $N/(\lim_{T \to \infty} A(T))$ equals $N\sqrt{1-\varepsilon^2}$.
The target includes $\varepsilon = 0$, with constant size and effective size both equal to $N$.

Source: [A. Eriksson, B. Mehlig, M. Rafajlovic and S. Sagitov, *The total branch length of sample
genealogies in populations of variable size* (Equations 1, 4, 6, 27 and
36–38)][eriksson2010total] (not read; unverified). -/
theorem_wanted sinusoidal_harmonicMean_effectiveSize (N ε ω : ℝ) (_hN : 0 < N)
    (hε : 0 ≤ ε) (hε' : ε < 1) (hω : 0 < ω) :
    let x := fun t : ℝ => 1 + ε * Real.sin (ω * t)
    let avg := fun T : ℝ => cumRate x T / T
    let Neff := N / limUnder atTop avg
    Tendsto avg atTop (𝓝 (1 / Real.sqrt (1 - ε ^ 2))) ∧
      Neff = N * Real.sqrt (1 - ε ^ 2) ∧
      (ε = 0 → (∀ t : ℝ, 0 ≤ t → N * x t = N) ∧ Neff = N)

end WantedExt.Biology.PopulationGenetics

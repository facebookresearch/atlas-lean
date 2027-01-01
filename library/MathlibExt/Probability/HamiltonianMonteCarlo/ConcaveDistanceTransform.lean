/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Concave distance transform for HMC contraction

The concave distance transform $f_{a,R_1}(r) = \int_0^r e^{-a \min\{s, R_1\}} \, ds$, for real
parameters $a > 0$ and $R_1 > 0$.

## Main definition

* `MathlibExt.Probability.HamiltonianMonteCarlo.concaveDistanceTransform`: the concave distance
  transform $f_{a,R_1}$.

## References

* [N. Bou-Rabee, A. Eberle and R. Zimmer, *Coupling and convergence for Hamiltonian Monte Carlo*
  (in the arXiv preprint, §2.5.2, (25)–(26) and (29)–(30) (p. 13))][bourabee2020coupling]
  (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Probability.HamiltonianMonteCarlo

/-- **Concave distance transform for HMC contraction.** For real parameters $a > 0$ and
$R_1 > 0$, the concave distance transform is the function of $r \ge 0$ given by

$$
f_{a,R_1}(r) = \int_0^r e^{-a \min\{s, R_1\}} \, ds.
$$

Allowing any real $a$, $R_1$ and $r$ is introduced here; the ranges above are the intended ones.

Source: as defined on the repository page
`graph/roadmap/Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/`
`wasserstein-curvature-and-mcmc-couplings/hmc-concave-distance-transform.md`, which credits
[N. Bou-Rabee, A. Eberle and R. Zimmer, *Coupling and convergence for Hamiltonian Monte Carlo*
(in the arXiv preprint, §2.5.2, (25)–(26) and (29)–(30) (p. 13))][bourabee2020coupling]
(not read; unverified). -/
noncomputable def concaveDistanceTransform (a R₁ r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, Real.exp (-a * min s R₁)

end MathlibExt.Probability.HamiltonianMonteCarlo

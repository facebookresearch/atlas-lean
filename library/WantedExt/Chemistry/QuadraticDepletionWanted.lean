/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.CoagulationTransport

@[expose] public section

namespace WantedExt.Chemistry.QuadraticDepletionWanted

open MeasureTheory
open scoped NNReal
open MathlibExt.Analysis.PDE.CoagulationTransport

/-- **Existence and uniqueness for coagulation with quadratic depletion.**
For every $c>0$, $\delta>0$, and Borel probability law $\nu$ on $[0,\infty)$, there is
exactly one family of Borel probability laws $(\mu_t)_{t\ge 0}$ with $\mu_0=\nu$
satisfying the following balance. The mass velocity is $-\psi(x)$ with $\psi(x)=cx^2/2$:
positivity of $c$ makes every positive mass decrease between coagulations, and positivity
of $\delta$ keeps the coagulation rate $1/(t+\delta)$ finite even at time zero.

For every $f\in C^1(\mathbb R)$ with $f$ and $\psi f'$ bounded on $[0,\infty)$, and every
$t\ge 0$, both time integrands are Lebesgue integrable on $[0,t]$, and
$\langle\mu_t,f\rangle=\langle\nu,f\rangle-\int_0^t\langle\mu_s,\psi f'\rangle\,ds
+\int_0^t\frac{\langle\mu_s\star\mu_s,f\rangle-\langle\mu_s,f\rangle}{s+\delta}\,ds$.

Reference: A. Lambert and E. Schertzer, *Coagulation-transport equations and the nested
coalescents*, Probability Theory and Related Fields 176 (2020), 77–147. -/
theorem_wanted existsUnique_isWeakSolution_quadraticDepletion
    (c δ : ℝ) (_hc : 0 < c) (_hδ : 0 < δ) (ν : ProbabilityMeasure ℝ≥0) :
    ∃! μ : ℝ≥0 → ProbabilityMeasure ℝ≥0,
      μ 0 = ν ∧
        IsWeakSolution (fun x : ℝ => c * x ^ 2 / 2) δ ν
          (fun t : ℝ => μ (Real.toNNReal t))

end WantedExt.Chemistry.QuadraticDepletionWanted

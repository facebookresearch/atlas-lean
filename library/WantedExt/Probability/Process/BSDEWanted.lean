/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.BSDEBsdeFeynmanKacOfClassical
public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BSDE
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.Probability.Process.BSDEBsdeComparison
public import MathlibExt.Probability.Process.BSDEBsdeExistsUnique

/-!
# Wanted: well-posedness and nonlinear Feynman–Kac for BSDEs (`bsde_comparison` proved)

The three basic theorems of the theory of backward stochastic differential equations, as surveyed
by S. Peng, *Backward stochastic differential equation, nonlinear expectation and their
applications*, Proc. ICM 2010 (Hyderabad), Vol. I, §§1.2–1.3, stated for a one-dimensional
Brownian motion and one-dimensional `Y` (`d = m = n = 1`) with the solution notion
`MathlibExt.Probability.BSDE.IsBSDESolution`:

* `bsde_existsUnique`: existence and uniqueness for Lipschitz generators (Pardoux and Peng,
  1990; Theorem 1.1 there);
* `bsde_comparison` (proved and re-exported above): the comparison theorem (Peng, 1992; El Karoui, Peng and Quenez, 1997;
  Theorem 1.2 there);
* `bsde_feynmanKac_of_classical`: the nonlinear Feynman–Kac formula `Y_t = u(t, X_t)` when the
  quasilinear PDE has a classical solution (Peng, 1991; Theorem 1.3 there and the paragraph after
  it).

## References

* S. Peng, *Backward stochastic differential equation, nonlinear expectation and their
  applications*, Proceedings of the International Congress of Mathematicians 2010, Vol. I,
  pp. 393–432, Hindustan Book Agency, 2010.
* E. Pardoux and S. Peng, *Adapted solution of a backward stochastic differential equation*,
  Systems Control Lett. 14 (1990), 55–61.
* N. El Karoui, S. Peng and M.-C. Quenez, *Backward stochastic differential equations in
  finance*, Math. Finance 7 (1997), 1–71.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.BSDE
open scoped NNReal ENNReal

namespace MathlibExt.Probability.BSDEWanted

end MathlibExt.Probability.BSDEWanted

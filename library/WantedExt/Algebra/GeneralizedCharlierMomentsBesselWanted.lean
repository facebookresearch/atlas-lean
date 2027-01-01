/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GraphicalModels.BayesianDirichletScore
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

namespace WantedExt.Algebra.GeneralizedCharlierMomentsBesselWanted

open Cslib.MachineLearning.GraphicalModels.BayesianDirichlet
open scoped BigOperators

/-- **Bessel evaluation of the zeroth and first generalized Charlier moments.**
For $a,\beta>0$, give each nonnegative integer $k$ the weight
$w_k=a^k/((\beta)_k k!)$, where $(\beta)_k$ is the rising factorial.
For $j\in\{0,1\}$, with $0^0=1$, the series $\sum_{k=0}^{\infty} k^j w_k$ converges to
$\Gamma(\beta)a^{(j+1-\beta)/2} I_{\beta+j-1}(2\sqrt{a})$, where $I_\nu$ is the modified
Bessel function of the first kind.

Source: Christophe Smet and Walter Van Assche, “Orthogonal polynomials on a bi-lattice,”
*Constructive Approximation* 36 (2012), 215–242; arXiv:1101.1817v1, §2.1. -/
theorem_wanted hasSum_generalizedCharlierMoment_besselI (a β : ℝ) (ha : 0 < a)
    (hβ : 0 < β) (j : ℕ) (hj : j = 0 ∨ j = 1) :
    let w (k : ℕ) : ℝ := a ^ k / (rising β k * (k.factorial : ℝ))
    let besselI (ν z : ℝ) : ℝ :=
      ∑' ℓ : ℕ, (z / 2) ^ (2 * (ℓ : ℝ) + ν) /
        ((ℓ.factorial : ℝ) * Real.Gamma ((ℓ : ℝ) + ν + 1))
    HasSum (fun k : ℕ => (k : ℝ) ^ j * w k)
      (Real.Gamma β * a ^ (((j : ℝ) + 1 - β) / 2) *
        besselI (β + (j : ℝ) - 1) (2 * Real.sqrt a))

end WantedExt.Algebra.GeneralizedCharlierMomentsBesselWanted

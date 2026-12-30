/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.MaxTwoSatSemidefiniteRelaxationDefs
public import MathlibExt.Combinatorics.Optimization.RandomHyperplane

/-!
# Random-hyperplane rounding for weighted MAX-2SAT
-/

public section

namespace WantedExt.ComputerScience.MaxTwoSatRounding

open MetaMathlibExt.Complexity.NPComplete.MaxTwoSat
open MetaMathlibExt.Complexity.NPComplete.MaxTwoSat.Relaxation
open MathlibExt.Combinatorics.Optimization.GoemansWilliamson (gwConstant)
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Goemans–Williamson rounding for MAX-2SAT.** Consider a formula on $n$ variables with
at most two literals per clause and nonnegative weights on clause occurrences. Empty clauses
and repeated literals are allowed. For real $\varepsilon$, take unit vectors in
$\mathbb R^{n+1}$, one per variable and one reference, whose objective is at least
$Z-\varepsilon$, where $Z$ is the SDP optimum. Draw a standard Gaussian vector $g$. Set each
variable true exactly when its vector and the reference have inner products with $g$ of the
same sign, counting zero as positive.

Goemans and Williamson claim that the expected satisfied weight is at least
$\alpha(Z-\varepsilon) \ge \alpha\,\mathrm{OPT}-\alpha\varepsilon$, where $\mathrm{OPT}$
is the maximum satisfied weight and
$\alpha=\min_{0<\theta\le\pi}(2/\pi)\theta/(1-\cos\theta)>0.87856$.
Unit weights give the count of satisfied clauses, with multiplicity.

Source: [M. X. Goemans and D. P. Williamson, *Improved Approximation Algorithms for Maximum
Cut and Satisfiability Problems Using Semidefinite Programming*
(§7.2, §2 and Lemma 3.5) (not read; unverified)][goemans1995improved]. -/
theorem_wanted goemans_williamson_max_two_sat (F : MaxTwoSatInstance) (hF : WellFormed F)
    (w : Fin F.2.1.length → ℝ≥0) {ε : ℝ} {v : Option (Fin F.1) → EuclideanSpace ℝ (Fin (F.1 + 1))}
    (hv : EpsilonOptimal F w ε v) :
    (gwConstant * (relaxationValue F w - ε) ≤
      ∫ g, satisfiedWeight F w (signAssignment F fun i => if 0 ≤ inner ℝ (v i) g then 1 else -1)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin (F.1 + 1))))) ∧
    gwConstant * maximumSatisfiedWeight F w - gwConstant * ε ≤
      gwConstant * (relaxationValue F w - ε) ∧
    (0.87856 : ℝ) < gwConstant ∧
    IsLeast ((fun θ : ℝ => 2 / Real.pi * (θ / (1 - Real.cos θ))) '' Set.Ioc 0 Real.pi) gwConstant

end WantedExt.ComputerScience.MaxTwoSatRounding

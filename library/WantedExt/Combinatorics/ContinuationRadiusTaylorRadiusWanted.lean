/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.OfScalars
public import MathlibExt.Analysis.TaylorCoeffAtZero

open scoped ENNReal NNReal Topology
open MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted (taylorCoeff)

namespace Complex

/-- **Disc continuation and Taylor convergence at zero.** Let $F$ be holomorphic on an open
set $U \subseteq \mathbb C$ containing $0$. Take $d$ to be the supremum of the positive real
numbers $s$ for which some holomorphic function on $|z| < s$ agrees with $F$ on a neighbourhood
of $0$. Then $d$ is positive and equals the radius of the Taylor series with coefficients
$a_n = F^{(n)}(0)/n!$, namely the supremum of the $r \ge 0$ for which $(|a_n|r^n)_{n \ge 0}$
is bounded. Both suprema are taken in $[0,\infty]$ and may be infinite.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (proof of Theorem IV.7,
p. 244; §IV.2.1, Note IV.4, pp. 230–231 and Theorem IV.1 with the discussion on pp. 232–233;
§IV.3.1, continuation on p. 239, Theorem IV.5 on p. 240 and entire functions on
p. 243)][flajolet2009analytic]. -/
public theorem_wanted continuation_radius_pos_and_eq_taylor_radius :
    ∀ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U → 0 ∈ U → DifferentiableOn ℂ F U →
      let S := {s : ℝ≥0 | 0 < s ∧ ∃ f : ℂ → ℂ,
        DifferentiableOn ℂ f (Metric.ball 0 (s : ℝ)) ∧ f =ᶠ[𝓝 0] F}
      let d := sSup ((fun s : ℝ≥0 => (s : ℝ≥0∞)) '' S)
      0 < d ∧ d = (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff F)).radius

end Complex

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.PolarClassicalQuinticConvergence
public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialFixedPoints
public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialWorstCase
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIteration
public import MathlibExt.LinearAlgebra.Matrix.PolarNewtonSchulzNormalized

/-!
# The Newton–Schulz convergence interval

The remaining statement concerns starting the scalar Newton–Schulz iteration outside its usual
convergence interval.

See Bernstein and Newhouse, *Old Optimizer, New Norm*, arXiv:2409.20325v2, Appendix A,
equations (36)–(37), for the cubic iteration and its convergence interval. The outside-basin
examples below are deductions from the scalar formula.
-/

namespace Matrix

open Filter Function Polynomial Set
open scoped Topology

/-- The interval $(0,\sqrt 3)$ is sufficient, not necessary, for the scalar cubic iteration
to converge to $1$. An initial $x>\sqrt 3$ with $x^3-3x-4=0$ maps to $-2$ and then to $1$.
In contrast, $9/5$ maps to $-27/125$ and converges to $-1$, by oddness and the positive basin.
Both examples follow from the scalar Newton–Schulz formula. -/
public theorem_wanted polarNewtonSchulzScalar_outside_basin :
    (∃ x : ℝ, Real.sqrt 3 < x ∧ x ^ 3 - 3 * x - 4 = 0 ∧
      polarNewtonSchulzScalar x = -2 ∧ (polarNewtonSchulzScalar^[2]) x = 1) ∧
    Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) (9 / 5)) atTop (𝓝 (-1 : ℝ))

end Matrix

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
public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationTendstoPolarNewtonSchulzIterateOfCompactSvd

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

end Matrix

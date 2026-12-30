/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.TemperedDistributionSectionModels
public import MathlibExt.Analysis.Distribution.Scaling
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall

/-!
# Convolution of a distribution with a compactly supported test function

For a distribution $T$ on $\mathbb{R}^n$ and a test function $k$, the convolution $T * k$ is
the function $x \mapsto \langle T, y \mapsto k(x - y) \rangle$.
-/

public section

namespace WantedExt.Analysis.DistributionTestFunctionConvolutionWanted

open MathlibExt.AlgebraicGeometry.TemperedDistributionSectionModels (ComplexDistribution)
open MathlibExt.AlgebraicGeometry.TemperedDistributionSectionModels (ComplexTest)
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)

/-- **Convolution of a distribution with a compactly supported test function.** Let $n$ be a
natural number, let $T$ be a distribution on $\mathbb{R}^n$, that is, a continuous
complex-linear functional on the space $C_c^\infty(\mathbb{R}^n; \mathbb{C})$ of compactly
supported smooth complex-valued test functions with its canonical LF topology, and let $k$ be
such a test function. The convolution $T * k$ is the complex-valued function on $\mathbb{R}^n$
defined at each point $x$ by evaluating $T$ on the test function $y \mapsto k(x - y)$:

$$(T * k)(x) = \langle T, y \mapsto k(x - y) \rangle.$$

The shifted test function is the affine precomposition of $k$ with negation followed by
translation by $x$.

Source: Semyon Dyatlov, *Lecture notes for 18.155: distributions, elliptic regularity, and
applications to PDEs*, 1 December 2026, §6.1, Definition 6.1, (6.2), p. 67 (the compactly
supported kernel case); §2.1, Definition 2.1, p. 27, and (2.4), p. 28
(https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=67). -/
def_wanted distributionTestFunctionConvolution (n : ℕ)
    (T : ComplexDistribution (Rn n) ⊤)
    (k : ComplexTest (Rn n) ⊤) :
    { f : Rn n → ℂ //
      ∀ x, f x = T (TestFunction.affinePrecomp (ContinuousLinearEquiv.neg ℝ) x k) }

end WantedExt.Analysis.DistributionTestFunctionConvolutionWanted

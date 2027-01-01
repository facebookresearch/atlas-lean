/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.DerivativeIntegralMeans
public import MathlibExt.Analysis.HadamardProductCircleBound
public import Batteries.Util.ProofWanted

/-!
# Uniform form of Brennan's conjecture

The conjecture asserts that the integral means `I_f(-2, r)` of normalized univalent functions `f`
of the unit disk are bounded by `C / (1 - r)` for one absolute constant `C`. The class `S` is
`MathlibExt.Analysis.HadamardProductCircleBoundWanted.ClassS`, and the means are
`MathlibExt.Analysis.Complex.DerivativeIntegralMeans.integralMean`.
-/

@[expose] public section

namespace MathlibExt.Analysis.UniformBrennanConjectureWanted

open MathlibExt.Analysis.HadamardProductCircleBoundWanted
open MathlibExt.Analysis.Complex.DerivativeIntegralMeans

/-- **Uniform form of Brennan's conjecture.** Let $\mathcal S$ be the class of injective
holomorphic maps $f$ of the open unit disk $\mathbb{D}$ with $f(0) = 0$ and $f'(0) = 1$, and let
$I_f(t, r) = \frac{1}{2\pi} \int_{-\pi}^{\pi} |f'(re^{i\theta})|^t \, d\theta$. The uniform form
of Brennan's conjecture is the assertion that there is an absolute constant $C$ with
$I_f(-2, r) \le C / (1 - r)$ for every $f \in \mathcal S$ and every $0 \le r < 1$.

Source: [D. Bertilsson, On Brennan's conjecture in conformal mapping][bertilsson1999brennan],
Abstract, (1); Section 1.2, (1.21) with $p = 2$, p. 8, and its Koebe-comparison form (1.23),
p. 9. Bertilsson's integral omits the factor $1/(2\pi)$. -/
def uniformConjecture : Prop :=
  ∃ C : ℝ, ∀ (S : ClassS) (r : ℝ), 0 ≤ r → r < 1 → integralMean S.f (-2) r ≤ C / (1 - r)

/-- **The uniform form of Brennan's conjecture holds.** There is an absolute constant $C$ such
that every injective holomorphic map $f$ of the open unit disk with $f(0) = 0$ and $f'(0) = 1$
satisfies
$\frac{1}{2\pi} \int_{-\pi}^{\pi} |f'(re^{i\theta})|^{-2} \, d\theta \le C / (1 - r)$ for every
$0 \le r < 1$.

Source: [D. Bertilsson, On Brennan's conjecture in conformal mapping][bertilsson1999brennan],
Abstract, (1), and Section 1.2, (1.21) with $p = 2$, p. 8. The source poses it as a conjecture
and does not prove it. -/
theorem_wanted uniformConjecture_holds : uniformConjecture

end MathlibExt.Analysis.UniformBrennanConjectureWanted

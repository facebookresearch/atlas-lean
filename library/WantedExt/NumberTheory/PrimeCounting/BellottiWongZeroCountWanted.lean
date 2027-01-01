/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.ZetaZeros
public import MathlibExt.NumberTheory.PrimeCounting.BellottiWongZeroCount
import Batteries.Util.ProofWanted

@[expose] public section

namespace MetaMathlibExt

open scoped BigOperators

/-!
## Bellotti–Wong zero-counting bound

`N(T)`, the number of nontrivial zeta zeros `ρ = β + iγ` with
`0 < γ ≤ T` counted with multiplicity, satisfies two explicit upper
bounds (the `+` halves of Theorem 1.1). This module states the second;
the first is proved in `MathlibExt.NumberTheory.PrimeCounting.BellottiWongZeroCount`.
The count sums
`meromorphicOrderAt` over the finite zero set in the strip box;
only upper bounds are filed since the ladders need `N(T)` from above.

Source: Lorenzo Bellotti and Kyle Wong, *Improved estimates for the
argument and zero-counting function of the Riemann zeta-function*
(with appendix by Andrew Fiori), arXiv:2412.15470v2 (accepted by
Math. Comp.), Theorem 1.1, <https://arxiv.org/html/2412.15470v2>.
-/

/-- **Second Bellotti–Wong bound on the zero-counting function.** For every real number
$T \ge e$, the number $N(T)$ of zeros $\rho = \beta + i\gamma$ of the Riemann zeta function with
$0 < \beta < 1$ and $0 < \gamma \le T$, counted with multiplicity, satisfies
$$
N(T) \le \frac{T}{2\pi} \log \frac{T}{2\pi e} + 0.11200 \log T + 0.12567 \log \log T + 3.77417.
$$

This bound is sharper than the first Bellotti–Wong bound for $T$ below about $e^{447.981}$. -/
public theorem_wanted bellotti_wong_zero_count_bound_small (T : ℝ) (hT : Real.exp 1 ≤ T) :
    (zetaZeroCount T : ℝ) ≤ T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1))
      + 0.11200 * Real.log T + 0.12567 * Real.log (Real.log T) + 3.77417

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Special values of Dirichlet L-functions at zero
-/

namespace DirichletCharacter

/-- **Value and derivative of a Dirichlet $L$-function at zero.** For an integer $k \ge 2$ and a
nonprincipal complex Dirichlet character $\chi$ modulo $k$, let $L(s,\chi)$ denote the entire
continuation of $\sum_{n=1}^\infty \chi(n)n^{-s}$ from $\Re s > 1$. Its value and complex
derivative at zero are given by

$$L(0,\chi) = -\frac{1}{k}\sum_{r=1}^{k-1} r\chi(r),$$

$$L'(0,\chi) = \sum_{r=1}^{k-1} \chi(r)\log\Gamma(r/k) - L(0,\chi)\log k,$$

where both logarithms are real natural logarithms.

Source: ATLAS, Dirichlet characters and L-functions, `dirichlet-l-derivative-at-zero-gamma.md`,
first display. -/
public theorem_wanted LFunction_zero_and_deriv {k : ℕ} (hk : 2 ≤ k)
    (χ : DirichletCharacter ℂ k) (hχ : χ ≠ 1) :
    letI : NeZero k := ⟨by omega⟩
    LFunction χ 0 = -1 / (k : ℂ) * ∑ r ∈ Finset.Ico 1 k, (r : ℂ) * χ r ∧
      HasDerivAt (LFunction χ)
        ((∑ r ∈ Finset.Ico 1 k, χ r * Real.log (Real.Gamma ((r : ℝ) / k))) -
          LFunction χ 0 * Real.log k) 0

end DirichletCharacter

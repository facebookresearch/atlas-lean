/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Explicit bounds for the reciprocal Mertens product
-/

namespace MetaMathlibExt

open Real

/-- **Reciprocal Mertens product up to four billion.** Let $\gamma$ be the Euler–Mascheroni
constant and $\log$ the natural logarithm. The proof target from the Dudek–Johnston preprint
is that for every real $2 \le x \le 4 \cdot 10^9$, the product over primes $p$ satisfies

$$
e^\gamma \log x < \prod_{p \le x} (1 - 1/p)^{-1}
  < e^\gamma \log x + \frac{2e^\gamma}{\sqrt{x}}.
$$

Source: [A. W. Dudek and D. R. Johnston, *Almost primes between all squares*
(arXiv:2501.18048v3, 2025, Lemma A.1, (A.1), p. 14)][dudek2025almost]. -/
public theorem_wanted dudek_johnston_mertens_product_small (x : ℝ) (hx : 2 ≤ x)
    (hx' : x ≤ 4 * 10 ^ 9) :
    let P := ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))⁻¹
    exp eulerMascheroniConstant * log x < P ∧
      P < exp eulerMascheroniConstant * log x + 2 * exp eulerMascheroniConstant / sqrt x

end MetaMathlibExt

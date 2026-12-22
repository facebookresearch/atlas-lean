/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Nth

/-! # Nonnegativity of Axler's auxiliary function `H₅`

A statement-only request from Axler's proof of his explicit bounds for the $n$th prime. The
source's one-indexed $p_n$ is `Nat.nth Nat.Prime (n - 1)`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Nonnegativity of Axler's auxiliary function $H_5$.** Let $p_n$ denote the $n$th prime, so
that $p_1 = 2$, and for an integer $n \ge 3$ write $w = \log\log n$, $y = \log n$ and
$z = \log p_n$. Let $P_5(x) = 3x^2 - 6x + 5.2$, $P_6(x) = x^3 - 6x^2 + 11.4x - 4.2$ and
$$H_5(n) = \frac{1.993\,w}{y^3 z} + \frac{P_6(w) - 3.15\,P_5(w)}{2y^4 z}
- \frac{12.85(w^2 - w + 1)}{y^4 z} - \frac{(w^2 - w + 1)^2}{y^4 z}.$$
Then $H_5(n) \ge 0$ for every integer $n \ge 234057667276344608$.

Source: C. Axler, *New estimates for the $n$th prime number*, arXiv:1706.03651v2 (2018),
Section 4, the polynomials $P_8$ and $P_9$ (here $P_5$ and $P_6$) and the function $H_5$ with a
free positive constant $B_5$. The value $B_5 = 1.993$ and the threshold
$n \ge 234057667276344608$ follow the journal version, C. Axler, *New estimates for the $n$th
prime number*, J. Integer Seq. 22 (2019), Article 19.4.2 (not read; unverified). -/
theorem_wanted axler_h5_nonneg (n : ℕ) (hn : 234057667276344608 ≤ n) :
    let w := Real.log (Real.log n)
    let y := Real.log n
    let z := Real.log (Nat.nth Nat.Prime (n - 1) : ℝ)
    0 ≤ 1.993 * w / (y ^ 3 * z) +
      ((w ^ 3 - 6 * w ^ 2 + 11.4 * w - 4.2) - 3.15 * (3 * w ^ 2 - 6 * w + 5.2)) / (2 * y ^ 4 * z) -
      12.85 * (w ^ 2 - w + 1) / (y ^ 4 * z) - (w ^ 2 - w + 1) ^ 2 / (y ^ 4 * z)

end

end MetaMathlibExt

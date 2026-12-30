/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Statistical distance bound for a bounded uniform mask

`Cslib.Crypto.PPML.BoundedUniformMask.statisticalDistance_lt` states that, for `1 ≤ k`, adding a
value `x < 2^k` to a mask uniform on `{0, …, 2^{k + κ} - 1}` and reducing modulo a prime
`q > 2^{k + κ + 1}` moves the mask's law by less than `2^{-κ}` in statistical distance.
-/

@[expose] public section

namespace Cslib.Crypto.PPML.BoundedUniformMask

/-- **Statistical distance bound for a bounded uniform mask.** Let $k \ge 1$ and $\kappa \ge 0$ be
integers, let $q > 2^{k + \kappa + 1}$ be prime, and fix an integer $x \in \{0, \dots, 2^k - 1\}$.
Let $U$ be uniform on $\{0, \dots, 2^{k + \kappa} - 1\}$ and set $Y = (x + U) \bmod q$, taking the
least nonnegative residue. Then the statistical distance between $Y$ and $U$ satisfies
$$\frac12 \sum_{c = 0}^{q - 1} \bigl|\Pr(Y = c) - \Pr(U = c)\bigr| < 2^{-\kappa}.$$
Here the laws of $U$ and $Y$ are probability mass functions on the natural numbers, the law of $Y$
being the image of the law of $U$ under $u \mapsto (x + u) \bmod q$.
The hypotheses `_hk` ($k \ge 1$) and `_hq` ($q$ prime) are kept from the result as stated; the
bound does not need them, since $x + U < 2^{k + \kappa + 1} < q$ and so $Y = x + U$.

Source: O. Catrina and A. Saxena, *Secure Computation with Fixed-Point Numbers*, Financial
Cryptography and Data Security (2010), LNCS 6052, doi:10.1007/978-3-642-14577-3_6, §2.1
(statistical distance) and §2.3 (shared random values) (not read; unverified). -/
public theorem_wanted statisticalDistance_lt (k κ q x : ℕ) (_hk : 1 ≤ k) (_hq : q.Prime)
    (hqk : 2 ^ (k + κ + 1) < q) (hx : x < 2 ^ k) :
    let U : PMF ℕ :=
      Cslib.Probability.PMF.uniformOfFinset (Finset.range (2 ^ (k + κ)))
        ⟨0, Finset.mem_range.mpr (by positivity)⟩
    let Y : PMF ℕ := U.map fun u => (x + u) % q
    (1 / 2 : ℝ) * ∑ c ∈ Finset.range q, |(Y c).toReal - (U c).toReal| < ((2 : ℝ) ^ κ)⁻¹

end Cslib.Crypto.PPML.BoundedUniformMask

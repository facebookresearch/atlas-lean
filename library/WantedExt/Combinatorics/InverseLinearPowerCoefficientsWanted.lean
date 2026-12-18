/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Complex.Wiman

/-! # Taylor expansion of a reciprocal power of a linear factor -/

namespace WantedExt.Combinatorics

/-- Let $\alpha$ be a nonzero complex number and $j$ a positive integer. Put
$f(z) = 1/(1-z/\alpha)^j$ and $c_n = \binom{n+j-1}{j-1}\alpha^{-n}$ for $n \ge 0$.
For every complex $z$ with $|z| < |\alpha|$, the series $\sum_{n\ge 0} c_n z^n$ converges
to $f(z)$. For every $n \ge 0$, the Taylor coefficient $f^{(n)}(0)/n!$ equals $c_n$.
When $j = 1$ the series is geometric with ratio $z/\alpha$.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(expanded second edition, §3.1, Eq. (3.1), p. 76)][pemantle2024acsv] and
[P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IV.5.1, proof of Theorem IV.9,
p. 256)][flajolet2009analytic] for the coefficients. These passages do not prove convergence
on the full open disc explicitly; for the series sum see Mathlib's
`hasSum_choose_mul_geometric_of_norm_lt_one` with index `j - 1` and ratio `z / α`. -/
public theorem_wanted inverse_linear_power_coefficients (α : ℂ) (hα : α ≠ 0)
    (j : ℕ) (hj : 1 ≤ j) :
    let f := fun z : ℂ => 1 / (1 - z / α) ^ j
    let c := fun n : ℕ => (Nat.choose (n + j - 1) (j - 1) : ℂ) * (α ^ n)⁻¹
    (∀ z : ℂ, ‖z‖ < ‖α‖ → HasSum (fun n : ℕ => c n * z ^ n) (f z)) ∧
      ∀ n : ℕ, Complex.wimanTaylorCoefficient f n = c n

end WantedExt.Combinatorics

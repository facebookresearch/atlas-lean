/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ComplementarySequences

/-!
# The two-case formula for small pyramidal orders

For $3 \le k \le 5$ and $n \ge 1$, the integer cube root of $\lfloor 6n/(k - 2) \rfloor$
gives two candidates for the $n$-th positive integer outside the $k$-gonal pyramidal
numbers with positive indices. The proof specializes `nthNonValue_pyramidal_two_case_le_eight`
in `MathlibExt.NumberTheory.ComplementarySequences` to the range in Corollary 4.

## References

* Chai Wah Wu, *Algorithms for Complementary Sequences*, INTEGERS 25 (2025), Article A95,
  Section 2.2.4, Corollary 4, Equation (7) and the following remark (p. 12).
-/

namespace MetaMathlibExt

/-- **Two-case formula for the non-pyramidal numbers when $k \le 5$.** Let $3 \le k \le 5$, and
for $j \ge 1$ let $P(k, j) = j (j + 1) ((k - 2) j - (k - 5))/6$ be the $k$-gonal pyramidal
numbers. For every integer $n \ge 1$, put $s = \lfloor \sqrt[3]{6n/(k - 2)} \rfloor$. Then the
$n$-th positive integer that is not of the form $P(k, j)$ with $j \ge 1$ equals $n + s - 1$ if
$6n \le s (s - 1) (s (k - 2) + k + 1)$, and $n + s$ otherwise.

Source: Chai Wah Wu, *Algorithms for Complementary Sequences*, INTEGERS 25 (2025),
Article A95, Corollary 4, Equation (7). -/
public theorem nthNonValue_pyramidal_two_case (k : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 5)
    (n : ℕ) (hn : 1 ≤ n) :
    let s := Nat.nthRoot 3 (6 * n / (k - 2))
    nthNonValue (fun j => j * (j + 1) * ((k - 2) * j + 5 - k) / 6) n =
      if 6 * n ≤ s * (s - 1) * (s * (k - 2) + k + 1) then n + s - 1 else n + s :=
  nthNonValue_pyramidal_two_case_le_eight k hk (hk'.trans (by decide)) n hn

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetFivePowerLeSeven


/-!
# Square-weighted consecutive constants for squares divisible by 625

For a square modulus at least two that is divisible by 625, the nonzero-square-weighted
consecutive constant is at most seven. The proof reduces to the full power of five in the
modulus, an even power with exponent at least four, where the bound is
`weightedConsecutiveConstant_squareSet_fivePower_le_seven`.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, Corollary 38.
-/

namespace MetaMathlibExt

/-- **Square-weighted consecutive constant of squares divisible by 625 is at most seven.** Let
$n \ge 2$ be a perfect square with $5^4 \mid n$. Write $S(n)$ for the set of nonzero squares in
$\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$ and $C_{S(n)}$ for the $S(n)$-weighted consecutive constant
of $\mathbb{Z}_n$. Then $C_{S(n)} \le 7$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Corollary 38. -/
public theorem weightedConsecutiveConstant_squareSet_square_divisible_fiveFourth
    (n : ℕ) (hn : 2 ≤ n) (hnSquare : IsSquare n) (hdiv : 5 ^ 4 ∣ n) :
    weightedConsecutiveConstant n (squareSet n) ≤ 7 := by
  have hp : Nat.Prime 5 := by decide
  have hrEven : Even (n.factorization 5) :=
    (Nat.isSquare_iff_even_factorization.mp hnSquare) 5 hp
  have hrFour : 4 ≤ n.factorization 5 :=
    (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hdiv
  have hpn : 5 ∣ n := (dvd_pow_self 5 (by decide : 4 ≠ 0)).trans hdiv
  refine (weightedConsecutiveConstant_squareSet_le_primePower
    n 5 (n.factorization 5) hn hp hpn rfl).trans ?_
  exact weightedConsecutiveConstant_squareSet_fivePower_le_seven _ hrEven hrFour

end MetaMathlibExt

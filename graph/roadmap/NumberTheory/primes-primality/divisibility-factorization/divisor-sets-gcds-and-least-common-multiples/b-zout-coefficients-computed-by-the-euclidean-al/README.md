# Bézout coefficients computed by the Euclidean algorithm

For all integers $x,y$, the extended Euclidean algorithm gives integer coefficients $A(x,y),B(x,y)$ satisfying $\gcd(x,y)=xA(x,y)+yB(x,y)$, with the greatest common divisor taken nonnegative, including $\gcd(0,0)=0$.

## Idea

Each remainder can be tracked as a combination of the two starting integers. Recording its two coefficients retains more information than computing the gcd alone.

## Statements

- [An integer linear combination equal to the greatest common divisor](an-integer-linear-combination-equal-to-the-great.md) — `Int.gcd_eq_gcd_ab`.

## In Mathlib

- [`Nat.gcd_greatest`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/GCD/Basic.lean#L35 "Nat.gcd_greatest") — the divisibility characterisation of the natural-number gcd.
- [`Int.coe_gcd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GCDMonoid/Nat.lean#L127 "Int.coe_gcd") — compatibility with the normalised gcd in the integer ring.
- [`PNat.gcd_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/PNat/Xgcd.lean#L445 "PNat.gcd_eq") — correctness of the positive-natural extended-gcd output.

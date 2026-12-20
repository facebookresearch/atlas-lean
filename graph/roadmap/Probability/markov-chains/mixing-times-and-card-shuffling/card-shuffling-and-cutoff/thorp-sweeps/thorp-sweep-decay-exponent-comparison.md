# Decay exponent comparison for the Thorp sweep bound

Let $D\ge 1$ be a real number, and let $p$ and $q$ be real numbers with $0<p\le q$. Then

$$
D^{-3/(4p)}\le D^{-3/(4q)}.
$$

## Depends on

- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

For a real base $D\ge1$, raising $D$ to a real exponent is nondecreasing in that exponent. Since $0<p\le q$, we have $1/q\le1/p$, so the exponents satisfy $-3/(4p)\le-3/(4q)$. At $D=1$ both powers are $1$.

## Sources

- [`Real.rpow_le_rpow_of_exponent_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L617-L619), for the real-power comparison at a base at least $1$.

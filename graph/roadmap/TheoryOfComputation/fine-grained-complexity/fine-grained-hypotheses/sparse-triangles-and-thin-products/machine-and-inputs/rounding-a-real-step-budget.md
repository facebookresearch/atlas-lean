# Rounding a real budget to a natural step bound

Let $r\ge0$ be rational and $C\in\mathbb R$. Define $T(n)$ to be the least natural number at least $C(n^r+1)$, for each $n\in\mathbb N$. Then $T$ satisfies the integer-power bound of exponent $r$: writing $r=p/q$ in reduced form, there exists $K\in\mathbb N$ such that $T(n)^q\le K n^p$ for every $n\ge2$. The ceiling is taken in the natural numbers, so it is zero for a nonpositive argument.

## Depends on

- [Integer-power bound for a natural step budget](integer-power-step-bound.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [Real power with a product exponent](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-mul.md)
- [Real power with a natural exponent](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-nat-cast.md)

## Proof sketch

For $n\ge2$ the source uses $n^r\ge1$ to bound the rounded value by $(2|C|+1)n^r$. Raising this bound to the denominator power and rounding the constant up gives the required natural constant.

## Sources

- anthropics/formal-math, [`rpow_pow_den, bigO_of_le_rpow, stepBound, bigO_stepBound`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/ThreeSumApsp/Statements/Exponents.lean#L25-L65).
- [Verification of this project tree](https://github.com/anthropics/formal-math/actions/runs/37411656515/job/112101231128).

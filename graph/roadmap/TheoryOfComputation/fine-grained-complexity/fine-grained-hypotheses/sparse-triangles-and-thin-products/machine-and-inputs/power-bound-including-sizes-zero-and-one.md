# Extending an integer-power bound to sizes zero and one

Let $r=p/q\ge0$ be rational in reduced form, with $q>0$. Let $T:\mathbb N\to\mathbb N$ and $K\in\mathbb N$ satisfy $T(n)^q\le K n^p$ for every $n\ge2$. Then at every natural size, including $0$ and $1$,

$$
T(n)\le \bigl(K+1+T(0)+T(1)\bigr)(n^r+1),
$$

where the right-hand side is real.

## Depends on

- [Integer-power bound for a natural step budget](integer-power-step-bound.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [Real power with a product exponent](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-mul.md)
- [Real power with a natural exponent](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-nat-cast.md)

## Proof sketch

For $n\ge2$ the source compares the $q$th powers to obtain $T(n)\le(K+1)n^r$. For $n<2$ it uses $T(n)\le T(0)+T(1)$.

## Sources

- anthropics/formal-math, [`le_mul_rpow_of_pow_le`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/ThreeSumApsp/Statements/Agreement.lean#L165-L175).
- anthropics/formal-math, [`le_stepBound_of_bigO`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/ThreeSumApsp/Statements/Agreement.lean#L209-L227).
- [Verification of this project tree](https://github.com/anthropics/formal-math/actions/runs/37411656515/job/112101231128).

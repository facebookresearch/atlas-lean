# Uniform separation of Archimedean twists at primes

For every real $T>0$ there is a constant $C_T\ge 0$ such that, for all real $x\ge 2$ and $|t|\le T$,

$$
\left|\sum_{p\le x}\frac{1-\cos(t\log p)}{p}
      - \log(1+|t|\log x)\right|\le C_T.
$$

The sum runs over primes and $\log$ is the natural logarithm. The sum is the squared pretentious distance up to $x$ between the constant function $1$ and the twist $n\mapsto n^{it}=\exp(it\log n)$ on positive integers. The estimate includes $t=0$, when the sum and the logarithm both vanish.

## Depends on

- [Prime numbers](../../primes-primality/prime-number.md)
- [Pretentious distance with reciprocal prime weights](pretentious-distance-multiplicative.md)

## Proof depends on

- [Abel summation for a differentiable weight](../../arithmetic-functions/abel-summation-with-a-differentiable-weight/converting-a-weighted-sum-to-an-integral-of-part.md)
- [Prime number theorem with an error term for Chebyshev's $\theta$](../prime-number-theorem/error-term-in-the-prime-number-theorem/prime-number-theorem-chebyshev-theta-err.md)

## Expansion

- A uniform $O_T(1)$ bound for the difference between the prime sum and $\int_2^x (1-\cos(t\log u))\,du/(u\log u)$.
- The estimate $\int_0^r (1-\cos v)\,dv/v=\log(1+r)+O(1)$ for $r\ge 0$.

## Sources

The uniform estimate is derived here.

- Mathlib, [primes up to a cutoff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/PrimeCounting.lean#L128-L132), `Nat.primesLE`, for the inclusive prime cutoff only.

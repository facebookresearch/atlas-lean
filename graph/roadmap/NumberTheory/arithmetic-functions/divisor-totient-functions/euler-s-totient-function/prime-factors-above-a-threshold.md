# Prime factors above a threshold and their totient factor

Let $r\ge1$ be an integer and $y>1$ a real number, and let $k$ be the number of distinct primes $p>y$ that divide $r$. Then

$$
k\le\frac{\log r}{\log y}\qquad\text{and}\qquad\prod_{p\mid r,\ p>y}\Bigl(1-\frac1p\Bigr)\ge1-\frac{\log r}{y\log y},
$$

where the product runs over the distinct primes $p>y$ that divide $r$ and is $1$ if there are none.

## Depends on

- [Prime number](../../../primes-primality/prime-number.md)

## Proof depends on

- The product of the distinct prime factors of $r$ divides $r$ (`Nat.prod_primeFactors_dvd` in Mathlib), and so does the product over a subset of them
- [Bernoulli's inequality $1 - x^k \le k(1 - x)$](../../../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/the-edge-isoperimetric-inequality-and-the-logari/klo-one-sub-pow-le.md), with $x=1-1/y$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.

# Sifted Liouville weights at the square-root cutoff

Let $a_n^\pm=1\pm\lambda(n)$ for the Liouville function $\lambda$ on positive
integers. For real $x\ge 2$ and $z>1$, let $P(z)=\prod_{p<z}p$ and set

$$
S^\pm(x,z)=\sum_{\substack{1\le n\le x\\ \gcd(n,P(z))=1}}a_n^\pm.
$$

Here $p,q$ range over primes, the empty product is $1$ and $\pi(x)$ counts
primes at most $x$. Whenever $x<z^3$ the two counts are

$$
S^+(x,z)=2+2\,\#\{(p,q):z\le p\le q,\ pq\le x\},\qquad
S^-(x,z)=2\,\#\{p:z\le p\le x\}.
$$

In particular, at $z=\sqrt{x}$ the plus sum is $4$ if $x$ is the square of a
prime and $2$ otherwise. As $x\to\infty$,

$$
S^+(x,\sqrt{x})=o(x/\log x),\qquad
S^-(x,\sqrt{x})=2\pi(x)+O(\sqrt{x})\sim\frac{2x}{\log x}.
$$

For fixed real $0<\delta<1/6$ and $z=x^{1/2-\delta}$ the corresponding limits are

$$
\lim_{x\to\infty}\frac{S^+(x,z)}{2x/\log x}
=\log\frac{1+2\delta}{1-2\delta},\qquad
\lim_{x\to\infty}\frac{S^-(x,z)}{2x/\log x}=1,
$$

with natural logarithms.

## Depends on

- [Liouville sign and complementary support weights](liouville-sign-and-complementary-support-weights.md)

## Proof depends on

- [Classification of sifted numbers strictly below the cubic cutoff](classification-of-sifted-numbers-strictly-below-the-cubic-cutoff.md)
- [Prime number theorem](../../prime-number-theorem/prime-number-theorem/prime-number-theorem.md)
- [Mertens' estimate for reciprocal primes](../../prime-number-theorem/mertens-theorems/dusart-reciprocal-prime-sum.md)

## Expansion

- Exact sifted counts for $x<z^3$.
- Prime-square contribution at $z=\sqrt{x}$.
- Asymptotic count of prime pairs at $z=x^{1/2-\delta}$.

## Sources

For Selberg's parity example at $z=\sqrt{x}$, with $S^+\le 4$ and
$S^-\sim 2x/\log x$, see Friedlander and Iwaniec (§16.1, pp. 311–314)
and the parity argument of Selberg and Bombieri. The exact counts for
$x<z^3$ and the two limits at $z=x^{1/2-\delta}$ are derived here.

- A. Selberg, *Lectures on Sieves*, in *Collected Papers*, Vol. II, Springer (1991), pp. 65–247, Section 20.
- E. Bombieri, *The asymptotic sieve*, Mem. Accad. Naz. dei XL (5) 1/2 (1975/76), 243–269.
- J. Friedlander and H. Iwaniec, [*Opera de Cribro*](https://doi.org/10.1090/coll/057), AMS Colloquium Publications 57 (2010), Chapter 16, Section 16.1, pp. 311–314.

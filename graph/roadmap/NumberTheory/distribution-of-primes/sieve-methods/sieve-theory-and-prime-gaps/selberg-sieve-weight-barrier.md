# Selberg's parity barrier for bounded sieve weights

For real $z\ge 2$ put $P(z)=\prod_{p<z}p$ and $V(z)=\prod_{p<z}(1-1/p)$,
where $p$ runs over primes and empty products are $1$. At real level $D>1$,
consider real weights $b_d$ on the positive integers with $|b_d|\le 1$,
supported on $d\mid P(z)$ with $d<D$. Call them lower weights if

$$
\sum_{d\mid m}b_d\le \mathbf{1}_{m=1}\qquad(m\mid P(z)),
$$

and upper weights if the inequality is reversed. Let $\mathcal L(z,D)$ be the
set of lower weights and write $B(b,z)=V(z)^{-1}\sum_{d\mid P(z)}b_d/d$.

For every fixed real $0<\varepsilon<1$,

$$
\lim_{z\to\infty}\ \sup_{1<D\le z^{2-\varepsilon}}
\sup_{b\in\mathcal L(z,D)} B(b,z)=0.
$$

This is a one-sided bound, uniform even with the further restriction
$D\le x^{1-\varepsilon}$ as $x,z\to\infty$. In particular at $z=\sqrt{x}$
no such lower weight gives a positive main term of order $x/\log x$ from
the densities $1/d$. More generally, among nonnegative sequences obeying
[the uniform divisor estimates](liouville-divisor-sums.md) in place of
$a_n^\pm$, there is no universal positive lower bound of that order for
either the mass on primes up to $x$ or the mass up to $x$ coprime to $P(\sqrt{x})$.

For the corresponding sieve functions, let $f,F:(0,2]\to\mathbb R$ be continuous at $2$, with $f\ge 0$.
Suppose for each fixed $0<s<2$ there are lower and upper weights $b^-,b^+$
at $D=z^s$ for all sufficiently large $z$ such that

$$
f(s)\le\liminf_{z\to\infty}B(b^-,z),\qquad
F(s)\ge\limsup_{z\to\infty}B(b^+,z).
$$

Then $f(s)=0$ and $F(s)\ge 2e^\gamma/s$ for $0<s\le 2$, where $\gamma$ is
Euler's constant and $\log$ is natural.

## Depends on

- [Common divisor estimates and sieve densities](liouville-divisor-sums.md)

## Proof depends on

- [Parity supports](liouville-sign-and-complementary-support-weights.md)
- [Sifted sums at the square-root cutoff](liouville-sifted-sums.md)
- [Prime number theorem](../../prime-number-theorem/prime-number-theorem/prime-number-theorem.md)
- [Explicit Mertens third theorem](../../prime-number-theorem/explicit-bounds-for-the-prime-counting-function/prod-one-sub-inv-prime-bounds.md)

## Expansion

- Sieve inequalities for the weighted counts.
- Uniform bound on the sum of the divisor errors.
- Vanishing of $f(s)$ for $0<s\le 2$.
- Lower bound on $F(s)$ for $0<s\le 2$.

## Sources

Selberg (§20) and Bombieri are the sources for the parity barrier:
$1\pm\lambda(n)$ preclude a lower bound of order $x/\log x$ from the
divisor estimates alone, and the sieve functions satisfy $f(s)=0$ and
$F(s)\ge 2e^\gamma/s$ for $0<s\le 2$, with the endpoint taken by continuity.
For $f(s)=0$ on $0<s<2$ see [Friedlander and Iwaniec, §16.1, pp. 311–314][friedlander2010opera].
The uniform formulation with the supremum over $1<D\le z^{2-\varepsilon}$
and all lower weights is derived here.

- A. Selberg, *Lectures on Sieves*, in *Collected Papers*, Vol. II, Springer (1991), pp. 65–247, Section 20.
- E. Bombieri, *The asymptotic sieve*, Mem. Accad. Naz. dei XL (5) 1/2 (1975/76), 243–269.
- J. Friedlander and H. Iwaniec, [*Opera de Cribro*](https://doi.org/10.1090/coll/057), AMS Colloquium Publications 57 (2010), Chapter 16, Section 16.1, pp. 311–314.

[friedlander2010opera]: https://doi.org/10.1090/coll/057

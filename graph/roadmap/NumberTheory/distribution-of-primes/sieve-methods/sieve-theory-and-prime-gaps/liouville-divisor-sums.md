# Uniform divisor sums for Selberg's parity sequences

Let $\lambda$ be the Liouville function, $a_n^\pm=1\pm\lambda(n)$ and
$L(y)=\sum_{1\le m\le y}\lambda(m)$ for real $y>0$. All indices are positive
integers, and an empty sum is zero. For real $x\ge 2$ and every $d\ge 1$,

$$
A_d^\pm(x):=\sum_{\substack{n\le x\\d\mid n}} a_n^\pm
=\left\lfloor\frac{x}{d}\right\rfloor
 \pm\sum_{\substack{n\le x\\d\mid n}}\lambda(n)
=\left\lfloor\frac{x}{d}\right\rfloor\pm\lambda(d)L(x/d).
$$

For every real $0<\varepsilon<1$ and $A>0$ there is a constant
$C_{\varepsilon,A}>0$ such that for both signs, every real $x\ge 2$ and
every integer $1\le d\le x^{1-\varepsilon}$,

$$
\left|A_d^\pm(x)-\frac{x}{d}\right|
\le C_{\varepsilon,A}\frac{x}{d(\log x)^A}.
$$

Here $\log$ is natural. The common density $g(d)=1/d$ on divisors of the
product of primes below $z$ satisfies the dimension-one condition: there is
an absolute $K\ge 1$ such that for all real $2\le w<z$,

$$
\prod_{w\le p<z}(1-1/p)^{-1}
\le \frac{\log z}{\log w}\left(1+\frac{K}{\log w}\right),
$$

where $p$ ranges over primes.

## Depends on

- [Selberg's parity sequences](liouville-sign-and-complementary-support-weights.md)
- [The dimension condition in the combinatorial sieve](brun-combinatorial-sieve-fundamental-lemma.md)

## Proof depends on

- [Complete multiplicativity of the Liouville function](../../../arithmetic-functions/multiplicative-functions/complete-multiplicativity-of-liouville-s-functio/adding-prime-factor-counts-under-multiplication.md)
- [Logarithmic savings for the Liouville sum](liouville-summatory-bound.md)
- [Sums of a completely multiplicative function over the multiples of an integer](../../../arithmetic-functions/multiplicative-functions/completely-multiplicative-functions/sums-over-the-multiples-of-an-integer.md), for the identity for $A_d^\pm(x)$
- [Logarithmic savings for sums up to a quotient](logarithmic-savings-for-sums-up-to-a-quotient.md), for the uniform error bound, including rounding
- [The Mertens product over an interval of primes](../../prime-number-theorem/mertens-theorems/mertens-product-over-an-interval-of-primes.md), for the condition of dimension one

## Expansion

The three steps, the exact identity, the uniform error bound and the bound for the prime product, have pages, listed above, in a general form. It remains to compare the statement with §16.1 of the book of Friedlander and Iwaniec.

## Sources

For the common main term $x/d$ with logarithmic savings uniformly up to
$d\le x^{1-\varepsilon}$ for both of Selberg's sequences, see Friedlander
and Iwaniec (§16.1, pp. 311–314) and the parity argument of Selberg and
Bombieri. The explicit prime-product bound with a single $K$ for all
$2\le w<z$ is derived here.

- A. Selberg, *Lectures on Sieves*, in *Collected Papers*, Vol. II, Springer (1991), pp. 65–247, Section 20.
- E. Bombieri, *The asymptotic sieve*, Mem. Accad. Naz. dei XL (5) 1/2 (1975/76), 243–269.
- J. Friedlander and H. Iwaniec, [*Opera de Cribro*](https://doi.org/10.1090/coll/057), AMS Colloquium Publications 57 (2010), Chapter 16, Section 16.1, pp. 311–314.

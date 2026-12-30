# The quotient by an associated prime has dimension at least the depth

Fix a Noetherian local ring $(R, \mathfrak m)$ and a finitely generated $R$-module $M$ of [depth](../local-depth.md) $\operatorname{depth} M$. An *associated prime* of $M$ is a prime ideal of $R$ that equals the annihilator $\{r \in R : rm = 0\}$ of some element $m \in M$.

**Lemma (Stacks Project).** For every associated prime $\mathfrak p$ of $M$, the [Krull dimension](../../krull-dimension/krull-dimension.md) of $R/\mathfrak p$ satisfies $\dim R/\mathfrak p \ge \operatorname{depth} M$.

## Depends on

- [Depth of a module over a local ring](../local-depth.md)
- [Krull dimension of a commutative semiring](../../krull-dimension/krull-dimension.md)

## Proof depends on

- [One le depth iff](../one-le-depth-iff.md), for the depth zero and depth one cases and for choosing a nonzerodivisor $x \in \mathfrak m$.
- [The zero divisors on a module over a Noetherian ring are the elements of its associated primes](../../../noetherian-and-artinian-rings/associated-primes-of-modules/zero-divisors-associated-primes.md), for $x \notin \mathfrak p$.
- [Dividing a Noetherian local ring by one element lowers its dimension by at most one](../../krull-dimension/dimension-of-quotient-by-one-element.md)
- [Support dimension after avoiding minimal primes](../../dimension-of-modules-and-regular-sequences/support-dimension-after-avoiding-minimal-primes.md), with [The support dimension of a quotient ring as a module](../../krull-dimension/krull-dimension-of-the-support-of-a-module/dimension-of-a-cyclic-quotient.md), for $\dim R/(\mathfrak p + (x)) = \dim R/\mathfrak p - 1$.
- [A prime minimal over an associated prime and an element is associated to a quotient by a power of it](primes-minimal-over-an-associated-prime-and-an-element.md)
- [Depth drops by one modulo a nonzerodivisor](../depth-quot-smul-top.md), applied to $x^n$.

## Expansion

A good expansion adds a page for the fact that a Noetherian local ring $A$ has Krull dimension equal to the largest of the dimensions $\dim A/\mathfrak r$ over its minimal primes $\mathfrak r$, which the Stacks Project uses with its argument omitted.

## Sources

- The Stacks Project Authors, *The Stacks Project*, version 586f51c (24 December 2026, the latest commit the site listed when it was read on 29 December 2026), Section 10.72, Lemma 10.72.9 and its proof, <https://stacks.math.columbia.edu/tag/0BK4>. Its proof leaves one step to the reader, with the hint named in the Expansion.

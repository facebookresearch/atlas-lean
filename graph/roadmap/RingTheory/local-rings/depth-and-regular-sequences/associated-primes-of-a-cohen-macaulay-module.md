# Associated primes of a Cohen–Macaulay module are minimal of full dimension

Throughout, $(R, \mathfrak m)$ denotes a Noetherian local ring, and $M$ a finitely generated [Cohen–Macaulay](cohen-macaulay-module.md) $R$-module. An *associated prime* of $M$ is a prime ideal of $R$ that equals the annihilator $\{r \in R : rm = 0\}$ of some element $m \in M$; write $\operatorname{Ass}(M)$ for the set of them.

**Lemma (Stacks Project).** Every associated prime $\mathfrak p$ of $M$ is a minimal prime of the [support](../../modules/module-support.md) $\operatorname{Supp}(M)$, and $\dim R/\mathfrak p$ equals the [dimension of the support](../krull-dimension/krull-dimension-of-the-support-of-a-module/prime-chains-in-the-support.md) $\dim \operatorname{Supp}(M)$. Consequently no associated prime of $M$ is embedded: each one is minimal in $\operatorname{Ass}(M)$.

## Depends on

- [Cohen–Macaulay module over a Noetherian local ring](cohen-macaulay-module.md)
- [Support of a module](../../modules/module-support.md)
- [Krull dimension of a commutative semiring](../krull-dimension/krull-dimension.md), for $\dim R/\mathfrak p$
- [Dimension measured by prime chains in the support](../krull-dimension/krull-dimension-of-the-support-of-a-module/prime-chains-in-the-support.md)
- [Prime ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

- [The quotient by an associated prime has dimension at least the depth](associated-primes-and-change-of-rings/associated-primes-have-dimension-at-least-the-depth.md)
- [Support is the union of the closed sets of the associated primes](../../noetherian-and-artinian-rings/associated-primes-of-modules/support-and-nilpotence-via-associated-primes/support-union.md), for associated primes lying in the support.
- [Minimal primes over the annihilator of a finitely generated module over a Noetherian ring are associated primes](../../noetherian-and-artinian-rings/associated-primes-of-modules/minimal-primes-associated.md)
- [The annihilator cuts out the support of a finite module](../graduate-commutative-algebra/supports-and-annihilators/finite-module.md), for $V(\mathfrak p) \subseteq \operatorname{Supp}(M)$.
- [The support dimension of a quotient ring as a module](../krull-dimension/krull-dimension-of-the-support-of-a-module/dimension-of-a-cyclic-quotient.md), for $\dim R/\mathfrak p \le \dim \operatorname{Supp}(M)$.
- [The Krull dimension of a Noetherian local ring is at most the number of generators of its maximal ideal](../noetherian-local-dimension-bound.md)
- [Module support dimension is bounded by ring dimension](../krull-dimension/krull-dimension-of-the-support-of-a-module/bound-by-the-ring-dimension.md)

## Sources

- The Stacks Project Authors, *The Stacks Project*, version 586f51c (24 December 2026, the latest commit the site listed when it was read on 29 December 2026), Section 10.103 (Cohen–Macaulay modules), Lemma 10.103.7 and its proof, <https://stacks.math.columbia.edu/tag/0BUS>, which the Stacks Project credits to EGA, Chapter 0, Proposition 16.5.4; and Section 10.72 (Depth), Lemma 10.72.9, <https://stacks.math.columbia.edu/tag/0BK4>.

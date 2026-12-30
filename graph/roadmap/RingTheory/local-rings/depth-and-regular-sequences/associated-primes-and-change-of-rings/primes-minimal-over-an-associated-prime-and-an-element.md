# A prime minimal over an associated prime and an element is associated to a quotient by a power of it

Fix a Noetherian local ring $(R, \mathfrak m)$ and a finitely generated $R$-module $M$. An *associated prime* of $M$ is a prime ideal of $R$ that equals the annihilator $\{r \in R : rm = 0\}$ of some element $m \in M$.

**Lemma (Stacks Project).** Let $x \in \mathfrak m$, let $\mathfrak p$ be an associated prime of $M$, and let $\mathfrak q$ be a [prime ideal](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md) minimal among the primes containing $\mathfrak p + (x)$. Then $\mathfrak q$ is an associated prime of $M/x^nM$ for some integer $n \ge 1$.

## Depends on

- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

- [Testing an associated prime by embedding a cyclic quotient](../../../noetherian-and-artinian-rings/associated-primes-of-modules/cyclic-submodule-test.md), for a submodule $N \subseteq M$ isomorphic to $R/\mathfrak p$.
- [Artin–Rees for a stable filtration](../../adic-and-derived-completion/adic-completion/artin-rees-and-krull-intersection/artin-rees-stable-filtration.md), for an $n$ with $N \cap x^nM \subseteq xN$, where $N \subseteq M$ is a submodule isomorphic to $R/\mathfrak p$.
- [The annihilator cuts out the support of a finite module](../../graduate-commutative-algebra/supports-and-annihilators/finite-module.md), for the support of the image of $N$ in $M/x^nM$.
- [Minimal primes over the annihilator of a finitely generated module over a Noetherian ring are associated primes](../../../noetherian-and-artinian-rings/associated-primes-of-modules/minimal-primes-associated.md)
- [Associated primes under an injective linear map](../../../noetherian-and-artinian-rings/associated-primes-of-modules/associated-primes-under-an-injection.md)

## Sources

- The Stacks Project Authors, *The Stacks Project*, version 586f51c (24 December 2026, the latest commit the site listed when it was read on 29 December 2026), Section 10.72, Lemma 10.72.8 and its proof, <https://stacks.math.columbia.edu/tag/0CN5>.

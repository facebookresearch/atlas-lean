# Depth under localization

Let $R$ be a [local](../local-rings-and-residue-fields/local-ring.md) [Noetherian](../../noetherian-and-artinian-rings/noetherian-ring.md) ring, $M$ a [finite](../../modules/finitely-generated-module.md) $R$-module, and $\mathfrak p \subset R$ a
[prime ideal](../../commutative-rings/prime-ideals-and-radicals/prime-ideal.md).
Write $R_{\mathfrak p}$ and $M_{\mathfrak p}$ for the
[localizations](../../../Algebra/modules/module-localization.md) at
$S = R \setminus \mathfrak p$. Then their [depths](local-depth.md) satisfy

$$
\operatorname{depth}(M_{\mathfrak p}) + \dim(R/\mathfrak p)
\geq \operatorname{depth}(M).
$$

where $\dim$ is the [Krull dimension](../krull-dimension/krull-dimension.md).

## Expansion

- Prove that $\dim(R/\mathfrak p) \geq \operatorname{depth}(M)$ for every associated prime $\mathfrak p$ of $M$ (Stacks, Tag 0BK4).

## Depends on

- [Local ring](../local-rings-and-residue-fields/local-ring.md)
- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Krull dimension of a commutative semiring](../krull-dimension/krull-dimension.md)
- [Prime ideal](../../commutative-rings/prime-ideals-and-radicals/prime-ideal.md)
- [Localization of a module](../../../Algebra/modules/module-localization.md)
- [Depth of a module over a local ring](local-depth.md)

## Proof depends on

- [Prime avoidance](../../commutative-rings/prime-ideals-and-radicals/prime-avoidance.md)
- [A finitely generated module over a Noetherian ring has only finitely many associated primes](../../noetherian-and-artinian-rings/associated-primes-of-modules/associated-primes-finite.md)
- [The zero divisors on a module over a Noetherian ring are the elements of its associated primes](../../noetherian-and-artinian-rings/associated-primes-of-modules/zero-divisors-associated-primes.md)
- [Depth drops by one modulo a nonzerodivisor](depth-quot-smul-top-add-one.md)
- [Depth drops by one modulo a nonzerodivisor](depth-quot-smul-top.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.72 (Depth), Lemma 10.72.10, <https://stacks.math.columbia.edu/tag/0FCC>.

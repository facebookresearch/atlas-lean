# Reading the structure map of a finite flat algebra from its local ranks

Let $f:R\to S$ be a unital map of commutative rings, with $S$ flat and finitely generated as an $R$-module via $f$, and for a prime $\mathfrak p$ of $R$ let $r(\mathfrak p)$ be the rank of the finite free $R_{\mathfrak p}$-module $R_{\mathfrak p}\otimes_R S$. Then $f$ is surjective if and only if the multiplication map $S\otimes_R S\to S$ is bijective, if and only if $r(\mathfrak p)\le1$ at every prime $\mathfrak p$ of $R$.

## Idea

For a finite flat commutative algebra, the rank of its underlying module at a prime tells whether the prime has a preimage in the algebra’s spectrum. Taken over all primes of the base, the same ranks distinguish three properties of the structure map: positive rank everywhere means injective, rank at most one everywhere means surjective, and rank exactly one everywhere means bijective. Here “finite” means finitely generated as a module, not just finitely generated as an algebra.

## Statements

- [Rank at most one detects surjectivity of the structure map](rank-at-most-one-and-surjectivity.md): the main statement.
- [Positive stalk rank detects a prime lying over a given prime](positive-rank-and-primes-over-a-point.md)
- [Positive rank at every prime detects injectivity](positivity-and-injectivity.md)
- [Rank one everywhere detects bijectivity of the structure map](constant-rank-one-and-bijectivity.md)

## Related results

- [Fitting ideal criterion for local freeness of constant rank](../fitting-ideals-of-finite-modules/constant-rank.md)

## Sources

- The Stacks Project, [Lemma 10.78.5 (Tag 00NZ)](https://stacks.math.columbia.edu/tag/00NZ), statement revision `7b250946152337025c5f232dd9ee3784d96339cc`, for freeness of a finitely generated flat module over a local ring. The four criteria for the given algebra map are the pinned results in the linked articles.

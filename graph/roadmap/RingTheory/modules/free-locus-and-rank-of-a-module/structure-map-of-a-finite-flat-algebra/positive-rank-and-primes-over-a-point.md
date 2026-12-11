# Positive stalk rank detects a prime lying over a given prime

Let $f:R\to S$ be a unital map of commutative rings. Assume that $S$ is flat and finitely generated as an $R$-module via $f$. For a prime $\mathfrak p$ of $R$, let $r(\mathfrak p)$ be the rank of the finite free $R_{\mathfrak p}$-module $R_{\mathfrak p}\otimes_R S$.

For each $\mathfrak p\in\operatorname{Spec}R$,

$$r(\mathfrak p)>0\quad\Longleftrightarrow\quad \text{there exists }\mathfrak q\in\operatorname{Spec}S\text{ with }f^{-1}(\mathfrak q)=\mathfrak p.$$

This is a test at the specified prime of the base, not a count of the primes above it.

## Sources

- The Stacks Project, [Lemma 10.78.5 (Tag 00NZ)](https://stacks.math.columbia.edu/tag/00NZ), statement revision `7b250946152337025c5f232dd9ee3784d96339cc`, for freeness of a finitely generated flat module over a local ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PrimeSpectrum.rankAtStalk_pos_iff_mem_range_comap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/Rank.lean#L43 "PrimeSpectrum.rankAtStalk_pos_iff_mem_range_comap").

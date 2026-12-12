# Rank at most one detects surjectivity of the structure map

Let $f:R\to S$ be a unital map of commutative rings. Assume that $S$ is flat and finitely generated as an $R$-module via $f$. For a prime $\mathfrak p$ of $R$, let $r(\mathfrak p)$ be the rank of the finite free $R_{\mathfrak p}$-module $R_{\mathfrak p}\otimes_R S$.

The following three conditions are equivalent:

1. Every element of $S$ is the image of an element of $R$ under $f$.
2. The $R$-linear multiplication map $S\otimes_R S\to S$, given on pure tensors by $s\otimes t\mapsto st$, is bijective.
3. At every prime $\mathfrak p$ of $R$, one has $r(\mathfrak p)\leq 1$.

The last condition permits rank zero at some primes. Bijectivity in the second condition refers to the multiplication map, not to $f$.

## Related results

- [A commutative ring map is surjective exactly when it is finite and epic](https://github.com/facebookresearch/atlas-lean/blob/5c13c4e5c424236284143fc179919640c3ff521d/graph/roadmap/RingTheory/commutative-rings/epimorphisms-of-commutative-rings/finite-epimorphisms.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Flat.tfae_algebraMap_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/Rank.lean#L98 "Module.Flat.tfae_algebraMap_surjective").

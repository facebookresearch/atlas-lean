# Positive rank at every prime detects injectivity

Let $f:R\to S$ be a unital map of commutative rings. Assume that $S$ is flat and finitely generated as an $R$-module via $f$. For a prime $\mathfrak p$ of $R$, let $r(\mathfrak p)$ be the rank of the finite free $R_{\mathfrak p}$-module $R_{\mathfrak p}\otimes_R S$.

The structure map $f$ is injective if and only if $r(\mathfrak p)>0$ for every prime $\mathfrak p$ of $R$.

The local ranks need not have a common positive value. The conclusion concerns injectivity on ring elements, not injectivity of the map on prime spectra.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.rankAtStalk_pos_iff_algebraMap_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/Rank.lean#L75 "Module.rankAtStalk_pos_iff_algebraMap_injective").

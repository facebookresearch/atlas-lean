# Rank one everywhere detects bijectivity of the structure map

Let $f:R\to S$ be a unital map of commutative rings. Assume that $S$ is flat and finitely generated as an $R$-module via $f$. For a prime $\mathfrak p$ of $R$, let $r(\mathfrak p)$ be the rank of the finite free $R_{\mathfrak p}$-module $R_{\mathfrak p}\otimes_R S$.

The equality $r(\mathfrak p)=1$ holds at every prime of $R$ if and only if $f:R\to S$ is bijective.

It is the specified unital ring map that identifies the algebra with its base in this case. The test is not merely whether some abstract isomorphism of modules or rings exists.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.algebraMap_bijective_iff_rankAtStalk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/Rank.lean#L119 "Module.algebraMap_bijective_iff_rankAtStalk").

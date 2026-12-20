# The map to the maximal-ideal completion reflects units

Let $(R,\mathfrak m)$ be a commutative local ring whose maximal ideal is finitely generated. Let $\iota:R\to\widehat R=\varprojlim_n R/\mathfrak m^n$ be its completion map. This homomorphism is local: for every $a\in R$, if $\iota(a)$ has a multiplicative inverse in $\widehat R$, then $a$ has a multiplicative inverse in $R$. The conclusion concerns units; it does not assert that $\iota$ is injective.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AdicCompletion.algebraMap_isLocalHom_of_fg](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/LocalRing.lean#L109 "AdicCompletion.algebraMap_isLocalHom_of_fg").

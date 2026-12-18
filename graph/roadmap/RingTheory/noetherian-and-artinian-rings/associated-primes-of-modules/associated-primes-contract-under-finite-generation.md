# Contracting a localized associated prime with finitely generated contraction

Let $R$ be a commutative ring with identity, $S$ a multiplicative submonoid of $R$, and $M$ an $R$-module. Let $\lambda:R\to B$ exhibit $B$ as a localization of $R$ at $S$, and let $f:M\to N$ be an $R$-linear map exhibiting $N$ as the localization of $M$ at $S$. Give $N$ a $B$-module structure compatible with its $R$-action via $\lambda$. For a module $X$ over $A$, write $\mathcal A_A(X)$ for the prime ideals that are radicals of annihilators of individual elements of $X$. Suppose an ideal $Q$ belongs to $\mathcal A_B(N)$. If $\lambda^{-1}(Q)$ is finitely generated **as an ideal of $R$**, then

$$\lambda^{-1}(Q)\in\mathcal A_R(M).$$

It is the contracted ideal, not the localized module or the ideal $Q$ of $B$, that is assumed finitely generated.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Proposition (17.10), p. 102, converse for a finitely generated prime of the original ring, using the element-annihilator convention.
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Lemma 10.63.15, Tag 0310](https://stacks.math.columbia.edu/tag/0310), part (2) concerns localization at the complement of a prime and uses actual annihilators. The cited sources agree with the radical convention over Noetherian commutative rings; the declaration here allows any multiplicative submonoid and any models of the localizations.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Module.associatedPrimes.comap_mem_associatedPrimes_of_mem_associatedPrimes_of_isLocalizedModule_of_fg](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Localization.lean#L78 "Module.associatedPrimes.comap_mem_associatedPrimes_of_mem_associatedPrimes_of_isLocalizedModule_of_fg"), [IsAssociatedPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L97 "IsAssociatedPrime"), [isAssociatedPrime_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L113 "isAssociatedPrime_iff").

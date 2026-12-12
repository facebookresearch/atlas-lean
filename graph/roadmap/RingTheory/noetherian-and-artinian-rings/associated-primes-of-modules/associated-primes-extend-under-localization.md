# Associated primes extend under localization

Let $R$ be a commutative ring with identity, $S$ a multiplicative submonoid of $R$, and $M$ an $R$-module. Let $\lambda:R\to B$ exhibit $B$ as a localization of $R$ at $S$, and let $f:M\to N$ be an $R$-linear map exhibiting $N$ as the localization of $M$ at $S$. Give $N$ a $B$-module structure compatible with its $R$-action via $\lambda$. For a module $X$ over $A$, write $\mathcal A_A(X)$ for the prime ideals that are radicals of annihilators of individual elements of $X$. For any ideal $Q$ of $B$,

$$\lambda^{-1}(Q)\in\mathcal A_R(M)\quad\Longrightarrow\quad Q\in\mathcal A_B(N).$$

There is no independent primeness assumption on $Q$ and no finite generation assumption on its contraction.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Proposition (17.10), p. 102, forward implication for a prime disjoint from the denominators and its extension, with actual element annihilators.
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Lemma 10.63.16, Tag 05BZ](https://stacks.math.columbia.edu/tag/05BZ), parts (1)–(2), for the usual fraction module and the element-annihilator convention. This gives the corresponding case for Noetherian base rings; the unrestricted statement with radicals uses the pinned declaration.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Module.associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Localization.lean#L38 "Module.associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule"), [IsAssociatedPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L97 "IsAssociatedPrime"), [isAssociatedPrime_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L113 "isAssociatedPrime_iff").

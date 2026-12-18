# Associated primes after localization over a Noetherian ring

Let $R$ be a Noetherian commutative ring with identity, $S$ a multiplicative submonoid, and $M$ any $R$-module. Let $\lambda:R\to B$ realize the localization at $S$. Suppose $f:M\to N$ realizes module localization at $S$, with $f$ linear over $R$ and the action of $B$ on $N$ restricting to its given $R$-action. Among **all** ideals $Q$ of $B$ one has the equality

$$\{Q:\lambda^{-1}(Q)\in\operatorname{Ass}_R(M)\}=\operatorname{Ass}_B(N).$$

Here the two sets of associated primes use radicals of element annihilators. No finite generation of $M$ is assumed.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Lemma 10.63.16, Tag 05BZ](https://stacks.math.columbia.edu/tag/05BZ), parts (1)–(3), in particular equality in (3), for Noetherian rings. Contraction identifies the primes of the usual localized ring with primes disjoint from the denominators; the pinned statement uses the preimage under contraction for any models of the two localizations.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Module.associatedPrimes.preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Localization.lean#L116 "Module.associatedPrimes.preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule"), [IsAssociatedPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L97 "IsAssociatedPrime"), [isAssociatedPrime_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L113 "isAssociatedPrime_iff").

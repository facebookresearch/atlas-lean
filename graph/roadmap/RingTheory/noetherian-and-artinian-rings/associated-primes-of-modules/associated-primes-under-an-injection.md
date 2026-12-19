# Associated primes under an injective linear map

Let $R$ be a commutative semiring with identity. Suppose $f:M\to N$ is an injective $R$-linear map between $R$-semimodules, whose additive structures are commutative monoids. Write $\mathcal A_R(X)$ for the primes of $R$ of the form $\sqrt{\operatorname{Ann}_R(x)}$ for some $x\in X$, where $\operatorname{Ann}_R(x)=\{r\in R:rx=0\}$. Then

$$\mathcal A_R(M)\subseteq\mathcal A_R(N).$$

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Proposition (17.5), p. 101, first inclusion, for a submodule of a module over a commutative ring, using actual element annihilators.
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Lemma 10.63.3, Tag 02M3](https://stacks.math.columbia.edu/tag/02M3), first inclusion. Its definition ([Tag 00LA](https://stacks.math.columbia.edu/tag/00LA)) uses annihilators without radicals. The conventions agree over Noetherian commutative rings; the sources do not treat the general semiring result.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [associatedPrimes.subset_of_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L161 "associatedPrimes.subset_of_injective"), [IsAssociatedPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L97 "IsAssociatedPrime"), [isAssociatedPrime_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L113 "isAssociatedPrime_iff").

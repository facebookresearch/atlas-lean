# Associated primes of the middle term of an exact sequence

Let $L\xrightarrow{f}M\xrightarrow{g}N$ be linear maps of semimodules over a commutative semiring $R$ with identity. Assume $f$ is injective and its image consists exactly of the elements of $M$ taken to zero by $g$. No surjectivity of $g$ is required. Write $\mathcal A_R(X)$ for the primes of $R$ of the form $\sqrt{\operatorname{Ann}_R(x)}$ for some $x\in X$, where $\operatorname{Ann}_R(x)=\{r\in R:rx=0\}$. Then

$$\mathcal A_R(M)\subseteq\mathcal A_R(L)\cup\mathcal A_R(N).$$

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Lemma 10.63.3, Tag 02M3](https://stacks.math.columbia.edu/tag/02M3), second inclusion for a short exact sequence of modules over a commutative ring, with associated primes defined by element annihilators. The displayed radical version agrees in the Noetherian ring case; neither semimodules nor the weaker hypothesis on the last map are asserted in that statement.
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Proposition (17.5), p. 101, second inclusion for the quotient by a submodule, using the book’s Definition (17.1).
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [associatedPrimes.subset_union_of_exact](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L167 "associatedPrimes.subset_union_of_exact"), [IsAssociatedPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L97 "IsAssociatedPrime"), [isAssociatedPrime_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L113 "isAssociatedPrime_iff").

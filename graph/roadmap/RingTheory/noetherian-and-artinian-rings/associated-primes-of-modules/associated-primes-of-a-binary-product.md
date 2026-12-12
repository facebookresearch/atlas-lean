# Associated primes of a binary product of semimodules

Let $M$ and $N$ be semimodules over a commutative semiring $R$ with identity, and give $M\times N$ its coordinatewise operations. Write $\mathcal A_R(X)$ for the primes of $R$ of the form $\sqrt{\operatorname{Ann}_R(x)}$ for some $x\in X$, where $\operatorname{Ann}_R(x)=\{r\in R:rx=0\}$. The associated primes of the product are precisely those of either factor:

$$\mathcal A_R(M\times N)=\mathcal A_R(M)\cup\mathcal A_R(N).$$

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Lemma 10.63.3, Tag 02M3](https://stacks.math.columbia.edu/tag/02M3), final equality for the binary direct sum of modules over a commutative ring, with prime annihilators rather than radicals. The binary sum is identified with its product; the conventions agree for Noetherian commutative rings.
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Exercise (17.6), p. 102, for finite direct sums with the element-annihilator convention; here only two summands correspond to the declaration.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [associatedPrimes.prod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L202 "associatedPrimes.prod"), [IsAssociatedPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L97 "IsAssociatedPrime"), [isAssociatedPrime_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L113 "isAssociatedPrime_iff").

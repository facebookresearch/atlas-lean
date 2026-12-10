# Localizing a valuation subring at a prime inside its field

Let $V$ be a valuation subring of a field $K$ and $P$ a prime ideal of $V$. Consider the following valuation subring of $K$ associated to $P$:

$$W_P=\{a/s\in K:a\in V,\ s\in V\setminus P\}.$$

With the inclusion $V\to W_P$, this subring realizes the localization of $V$ at $P$: it has the universal property of inverting $V\setminus P$. The denominators in the display are nonzero because $0\in P$.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Lemma 10.50.9, Tag 088Y](https://stacks.math.columbia.edu/tag/088Y), the prime-localization assertion; the chosen realization in the ambient field is the one in the pinned declaration.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [ValuationSubring.ofPrime_localization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/ValuationSubring.lean#L312 "ValuationSubring.ofPrime_localization"), [ValuationSubring.ofPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/ValuationSubring.lean#L296 "ValuationSubring.ofPrime").

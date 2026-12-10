# Laurent series as a localization of power series

Let $R$ be any commutative ring with identity. Under the natural map from $R[[X]]$, the ring $R((X))$ is the localization at the multiplicative set $\{X^n:n\ge 0\}$. Thus $R[[X]][1/X]$ denotes this same localization as an $R[[X]]$-algebra. Neither an integral-domain nor a field hypothesis on $R$ is required.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 0BI0](https://stacks.math.columbia.edu/tag/0BI0), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [proof, lines 8156–8163](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L8156-L8163), for the localization identity over the coefficient field in that proof; the credited statement allows every commutative ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [LaurentSeries.of_powerSeries_localization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LaurentSeries.lean#L292 "LaurentSeries.of_powerSeries_localization").

# Surjectivity modulo the ideal suffices for surjectivity on completions

Let $I$ be an ideal of a commutative ring $R$ with identity and let $f:M\to N$ be $R$-linear. Suppose that $M\xrightarrow{f}N\to N/IN$ is onto. Then the induced $I$-adic completion map $\widehat f:\widehat M\to\widehat N$ is onto. Neither module is required to be finitely generated.

## Sources

- The Stacks Project, [Commutative Algebra, Lemma 10.96.1 (Tag 0315)](https://stacks.math.columbia.edu/tag/0315), revision 58aa52616ac4dd2abbe09658e4f090f126371076, part (1), with the hypothesis expressed on $M/IM\to N/IN$.
- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (22.21), p. 135 and solution p. 235, for the special case that $f$ itself is surjective.
- Mathlib: [AdicCompletion.map_surjective_of_mkQ_comp_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/Functoriality.lean#L416 "AdicCompletion.map_surjective_of_mkQ_comp_surjective").

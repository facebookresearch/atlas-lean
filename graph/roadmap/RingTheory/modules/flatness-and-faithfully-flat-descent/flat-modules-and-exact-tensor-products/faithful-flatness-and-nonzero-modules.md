# Faithful flatness tested on nonzero modules

Let $M$ be a module over a commutative ring $R$ with identity. The following conditions together are equivalent to faithful flatness of $M$ over $R$: $M$ is flat, and $M\otimes_R N$ is nonzero for every nonzero $R$-module $N$. The test may be made with $N$ in the larger of the universes of $R$ and $M$.

## Sources

- The Stacks Project, [Algebra, Lemma 10.39.15 (Tag 00HP)](https://stacks.math.columbia.edu/tag/00HP), revision 58aa52616ac4dd2abbe09658e4f090f126371076, conditions (1) and (2), characterizing faithful flatness among flat modules. The source does not impose a type-universe convention.
- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, Exercise (9.4)(1)–(2) and §(9.5), p. 55.
- Mathlib: [Module.FaithfullyFlat.iff_flat_and_lTensor_faithful](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/FaithfullyFlat/Basic.lean#L158 "Module.FaithfullyFlat.iff_flat_and_lTensor_faithful").

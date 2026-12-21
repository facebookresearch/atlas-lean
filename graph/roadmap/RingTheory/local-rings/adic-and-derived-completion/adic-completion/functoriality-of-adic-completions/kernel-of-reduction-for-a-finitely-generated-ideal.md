# The kernel of reduction for a finitely generated ideal of definition

For a commutative ring $R$ with identity, let $I$ be a finitely generated ideal and $M$ any $R$-module. For every integer $n\geq0$, the kernel of the $R$-linear projection $\widehat M\to M/I^nM$ from the $I$-adic completion is exactly $I^n\widehat M$. Here the ideal acts through the $R$-module structure of $\widehat M$.

## Sources

- The Stacks Project, [Commutative Algebra, Lemma 10.96.3 (Tag 05GG)](https://stacks.math.columbia.edu/tag/05GG), revision 58aa52616ac4dd2abbe09658e4f090f126371076, part (2), the kernel equality for positive exponents. The declaration includes exponent zero.
- Mathlib: [AdicCompletion.pow_smul_top_eq_ker_eval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/Completeness.lean#L150 "AdicCompletion.pow_smul_top_eq_ker_eval").

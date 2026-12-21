# The adic completion of a module as compatible residues

Let $I$ be an ideal of a commutative ring $R$ with identity, and let $M$ be an $R$-module. The $I$-adic completion $\widehat M$ consists of families $(x_n)_{n\geq0}$ in which $x_n$ belongs to $M/I^nM$ and, whenever $m\leq n$, reduction from $M/I^nM$ to $M/I^mM$ carries $x_n$ to $x_m$.

## Sources

- The Stacks Project, [Commutative Algebra, §10.96 (Tag 00M9)](https://stacks.math.columbia.edu/tag/00M9), revision 58aa52616ac4dd2abbe09658e4f090f126371076, opening construction in terms of the inverse system of quotients.
- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (22.8), pp. 132–133, for the inverse-limit description, applied to the adic filtration of (22.1).
- Mathlib: [AdicCompletion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/Basic.lean#L172 "AdicCompletion").

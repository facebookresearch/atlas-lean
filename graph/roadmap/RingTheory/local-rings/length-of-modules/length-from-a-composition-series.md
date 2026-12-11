# Counting the steps of a composition series

Let $R$ be an associative ring with identity and $M$ a left $R$-module. Suppose a finite chain $0=M_0\subsetneq M_1\subsetneq\cdots\subsetneq M_t=M$ is a composition series, meaning that every $M_i/M_{i-1}$ is simple. Its number of strict steps is the length of the whole module:

$$\ell_R(M)=t.$$

The endpoints $0$ and $M$ are required. The case $t=0$ is allowed.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Theorem (19.3), first assertion, pp. 112–113; see (19.1) on p. 112 for the descending indexing convention.
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Lemma 10.52.11, Tag 00J3](https://stacks.math.columbia.edu/tag/00J3), part (1), over a commutative ring. The pinned statement allows noncommutative scalars and takes the indicated series as input.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Module.length_compositionSeries](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L65 "Module.length_compositionSeries").

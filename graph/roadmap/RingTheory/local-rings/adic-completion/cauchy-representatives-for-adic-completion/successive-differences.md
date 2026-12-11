# Testing prescribed adic precision on successive differences

Let $R$ be a commutative ring with identity, $I$ an ideal of $R$, and $M$ an $R$-module. For any sequence $x:\mathbb N\to M$, the condition

$$
x_n-x_m\in I^mM\quad\text{whenever }m\le n
$$

is equivalent to the single-step test $x_{n+1}-x_n\in I^nM$ for every $n\ge0$. Both sides concern the given indexing, without passing to a subsequence.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (22.1), pp. 130–131, for the comparison of all pairwise differences with consecutive differences using telescoping in a fixed filtration step. The declaration uses $I^nM$ at step $n$, rather than an unspecified tail for each fixed filtration step.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AdicCompletion.isAdicCauchy_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/Basic.lean#L513 "AdicCompletion.isAdicCauchy_iff").

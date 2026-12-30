# Uniform integrability of conditional expectations

Let $\mu$ be a finite measure on a measurable space $(\Omega,\mathcal F)$, let
$g:\Omega\to\mathbb R$ be $\mu$-integrable and let $I$ be any index set.
Let $(\mathcal G_i)_{i\in I}$ be a family of sub-σ-algebras of $\mathcal F$,
not necessarily ordered by inclusion.
For $i\in I$, write $Y_i=\mathbb E_\mu[g\mid\mathcal G_i]$ for the conditional
expectation of $g$ given $\mathcal G_i$.

The family $(Y_i)_{i\in I}$ is uniformly integrable: for every $\varepsilon>0$ there
is a finite $C\ge0$ such that for every $i\in I$,

$$
\int_{\{|Y_i|\ge C\}} |Y_i|\,d\mu\le\varepsilon.
$$

This condition is vacuous if $I$ is empty.

## Sources

- Mathlib, [`MeasureTheory.Integrable.uniformIntegrable_condExp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConditionalExpectation/Real.lean#L299-L301) and the tail criterion [`MeasureTheory.uniformIntegrable_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/UniformIntegrable.lean#L804-L809).

# A Mellin transform turns decaying exponentials into Dirichlet terms

Let $I$ be a countable index set and $F:(0,\infty)\to\mathbb C$. Take $a_i\in\mathbb C$, $q_i\in\mathbb R$, with $q_i>0$ whenever $a_i\ne0$. Suppose $F(t)=\sum_i a_i e^{-\pi q_i t}$ as a convergent family at every $t>0$. For $s\in\mathbb C$ with $\Re(s)>0$, assume $\sum_{i:a_i\ne0}|a_i|/q_i^{\Re(s)}<\infty$. Writing $\Gamma$ for the gamma function, the family $\pi^{-s}\Gamma(s)a_i/q_i^s$, with zero entries when $a_i=0$, has sum equal to the Mellin transform $\int_0^\infty t^{s-1}F(t)\,dt$.

## Idea

For one active term, rescaling the integration variable by $\pi q_i$ leaves a gamma integral and a power of $q_i$ outside. The summability hypothesis allows this calculation to be made across the family.

## Statements

- [The gamma factor in a sum of exponential kernels](the-gamma-factor-in-a-sum-of-exponential-kernels.md) — `hasSum_mellin_pi_mul`.

## In Mathlib

- [`WeakFEPair.functional_equation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/AbstractFuncEq.lean#L427 "WeakFEPair.functional_equation") — The functional equation for the completed Mellin transforms of a paired kernel.

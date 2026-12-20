# Holomorphy of Eisenstein series

For an integer weight $k\geq3$, a natural number $N$ and a pair $a$ of residue classes modulo $N$, the Eisenstein series attached to $a$ is holomorphic on the complex upper half-plane. Its terms are $(cz+d)^{-k}$ for the integer pairs $(c,d)$ with $\gcd(c,d)=1$ in class $a$. The assertion includes $N=0$, when a residue class specifies an integer pair exactly.

## Idea

For a primitive integer pair, $cz+d$ has no zero in the upper half-plane: if $c\ne0$ its zero is real, and if $c=0$ then $d=\pm1$. Finite partial sums are consequently holomorphic. Local uniform convergence, rather than just pointwise convergence, lets the limit inherit holomorphy.

## Statements

- [Complex differentiability on the upper half-plane](complex-differentiability-on-the-upper-half-plan.md) — `EisensteinSeries.eisensteinSeriesSIF_mdifferentiable`.

## In Mathlib

- [`EisensteinSeries.div_linear_zpow_differentiableOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/EisensteinSeries/MDifferentiable.lean#L35 "EisensteinSeries.div_linear_zpow_differentiableOn") — complex differentiability of an individual summand is the first step.

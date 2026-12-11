# The free locus of a finitely presented module is open

Let $M$ be a finitely presented module over a commutative ring $R$ with identity. The set $U_R(M)$ of primes $\mathfrak p$ such that $M_{\mathfrak p}$ is a free $R_{\mathfrak p}$-module is open in the Zariski topology of $\operatorname{Spec}R$. Equivalently, each such prime is in a principal open subset contained in $U_R(M)$. No reducedness or Noetherian hypothesis on $R$ is required.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (12.24)(2), p. 75, for freeness spreading from a localization of a finitely presented module to localization at one element of the multiplicative set, with the same finite rank. Openness of the locus is the formulation in the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.isOpen_freeLocus](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/FreeLocus.lean#L167 "Module.isOpen_freeLocus").

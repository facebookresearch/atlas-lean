# Adic Cauchy sequences with prescribed precision

Let $R$ be a commutative ring with identity, $I$ an ideal of $R$, and $M$ an $R$-module. A sequence $(x_n)_{n\geq0}$ in $M$ satisfies the **adic Cauchy condition with prescribed precision** if, for every $m\leq n$,

$$
x_n-x_m\in I^mM.
$$

The index $m$ is itself the accuracy bound: the residue of $x_m$ modulo $I^mM$ may not change at any later index.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (22.1), pp. 130–131, for the ordinary Cauchy condition with an eventual bound depending on the requested precision; proof of Proposition (22.8), p. 133, for the displayed stronger congruences satisfied by levelwise lifts of a compatible family. The pinned predicate prescribes the bound.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AdicCompletion.IsAdicCauchy](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/Basic.lean#L427 "AdicCompletion.IsAdicCauchy").

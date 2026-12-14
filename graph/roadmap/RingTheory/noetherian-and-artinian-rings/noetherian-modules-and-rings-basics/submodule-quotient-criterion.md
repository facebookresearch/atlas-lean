# The submodule and quotient criterion for a Noetherian module

Let $R$ be a ring with identity, not necessarily commutative, $M$ a left $R$-module and $N$ a submodule. Then $M$ is Noetherian over $R$ if and only if both $N$ and $M/N$ are Noetherian over $R$, with the inherited and quotient actions respectively.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Proposition (16.16)(2), p. 98, for a commutative base ring.
- J. S. Milne, *A Primer of Commutative Algebra*, v4.03, 23 March 2020, <https://www.jmilne.org/math/xnotes/CA.pdf>, Proposition 3.3(c), pp. 9–10, for a short exact sequence over a commutative ring, here specialized to the inclusion of $N$ and the quotient map.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [isNoetherian_iff_submodule_quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Noetherian/Basic.lean#L212 "isNoetherian_iff_submodule_quotient").

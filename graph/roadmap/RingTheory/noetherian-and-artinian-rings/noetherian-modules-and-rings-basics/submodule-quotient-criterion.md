# The submodule and quotient criterion for a Noetherian module

Let $R$ be a commutative ring with identity. Given an $R$-module $M$ and a submodule $N$, consider the exact sequence $0\to N\to M\to M/N\to 0$ with the inclusion and quotient maps. The module $M$ is Noetherian precisely when $N$ and $M/N$ are both Noetherian as $R$-modules.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Proposition (16.16)(2), p. 98.
- J. S. Milne, *A Primer of Commutative Algebra*, v4.03, 23 March 2020, <https://www.jmilne.org/math/xnotes/CA.pdf>, Proposition 3.3(c), pp. 9–10, for the short exact sequence above.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [isNoetherian_iff_submodule_quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Noetherian/Basic.lean#L212 "isNoetherian_iff_submodule_quotient").

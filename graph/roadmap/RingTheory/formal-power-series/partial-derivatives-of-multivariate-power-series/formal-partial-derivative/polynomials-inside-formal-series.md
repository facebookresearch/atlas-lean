# Polynomial and series partial derivatives agree on polynomials

Let $R$ be a commutative semiring with identity and $I$ any set of variables. Let $\iota:R[X_j:j\in I]\to R[[X_j:j\in I]]$ regard a polynomial as a series with the same coefficients. For every $i\in I$ and every polynomial $p$,

$$D_i^{\mathrm{series}}(\iota(p))=\iota(D_i^{\mathrm{poly}}p).$$

Here both operators differentiate in $X_i$. The equality is an equality of formal series, not an assertion that a general series has finite support.

## Sources

- B. Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7 (1 August 2026), Definition 8.12 and the monomial computation following it, p. 47, for the finite-variable field setting.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00RX](https://stacks.math.columbia.edu/tag/00RX), proof, for the usual coordinate derivations on a polynomial ring in finitely many variables. The declaration compares the two operations for arbitrary variable sets over commutative semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.pderiv_coe](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Derivative.lean#L131 "MvPowerSeries.pderiv_coe").

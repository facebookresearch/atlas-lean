# Truncating a first partial derivative

Let $R$ be a commutative semiring with identity and $I$ any set of variables. Assume variable indices have decidable equality and fix $i\in I$. For a finitely supported vector $\nu:I\to\mathbb N$, let $T_\nu$ truncate a series to the polynomial retaining exactly the monomials $X^\alpha$ with $\alpha_j\leq\nu_j$ for every $j$ and $\alpha\ne\nu$. Let $e_i$ be one in coordinate $i$ and zero elsewhere. For every multivariate formal series $f$ over $R$,

$$T_\nu(D_i^{\mathrm{series}} f)=D_i^{\mathrm{poly}}(T_{\nu+e_i}f).$$

The input cutoff is raised in just one coordinate. This is not truncation by total degree, nor does it require strict inequality in every coordinate.

## Sources

- B. Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7 (1 August 2026), Definitions 3.8 and 8.12, pp. 11 and 47, for the coordinatewise term rule in finitely many variables. This source does not state the strict multi-index truncation identity; the pinned statement uses the cutoff from [the truncation definition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Trunc.lean#L179-L189).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.trunc_pderiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Derivative.lean#L154 "MvPowerSeries.trunc_pderiv").

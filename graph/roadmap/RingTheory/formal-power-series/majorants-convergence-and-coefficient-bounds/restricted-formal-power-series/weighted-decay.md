# Restrictedness as decay outside finite sets of monomials

Let $R$ be a normed ring, $S$ any set of variables and $c:S\to\mathbb R$ a weight function. For a finitely supported exponent $t:S\to\mathbb N$, let $a_t$ denote the coefficient of $X^t$ in a formal series $f$ over $R$. Form the real number

$$
b_t=\lVert a_t\rVert\prod_{s\in\operatorname{supp}(t)}c(s)^{t(s)}.
$$

The series is **restricted at $c$** if for each $\varepsilon>0$ there are only finitely many exponents $t$ with $|b_t|\ge\varepsilon$. The product for the constant monomial is $1$. Finiteness here concerns the set of exceptional monomials, not the number of variables.

## Remarks

For the complete-field, positive-polyradius construction see [Tate algebra and generalized polyradius Gauss norm](../../../../AlgebraicGeometry/nonarchimedean-geometry/berkovich-spaces/tate-algebra-and-gauss-norm.md). For the separate upper-bound condition see [Boundedness of weighted coefficients](https://github.com/facebookresearch/atlas-lean/blob/41d18fe58fe1771f8119f1bfee724062bb7dc0d4/graph/roadmap/RingTheory/formal-power-series/majorants-convergence-and-coefficient-bounds/gauss-norms-of-formal-power-series/bounded-weights.md).

## Sources

- Kiran S. Kedlaya, [*Tate algebras (or, Commutative algebra revisited)*](https://kskedlaya.org/18.727/tate-algebras.pdf), MIT 18.727, fall 2004 (PDF dated 23 September 2004), p. 1, “Tate algebras,” for the finite-exception condition with finitely many variables and unit weights over a complete ultrametric field.
- Xavier Caruso, Tristan Vaccon and Thibaut Verron, [*Gröbner bases over Tate algebras*](https://arxiv.org/pdf/1901.09574v1), arXiv:1901.09574v1 (28 January 2019), §2.1, Definition 2.1, PDF p. 2, for a complete discretely valued field and rational logarithmic radii. The pinned definition permits a normed ring, arbitrary real weights and any variable set.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.IsRestricted](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Restricted.lean#L46 "MvPowerSeries.IsRestricted").

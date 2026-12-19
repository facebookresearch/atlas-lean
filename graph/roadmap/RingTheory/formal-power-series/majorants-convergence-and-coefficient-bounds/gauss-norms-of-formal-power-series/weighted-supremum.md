# The weighted coefficient supremum of a formal series

Let $R$ be a unital semiring, let $S$ be any set of variables, and take functions $v:R\to\mathbb R$ and $c:S\to\mathbb R$. For a formal power series $f$, write $a_t$ for the coefficient with exponent $t:S\to\mathbb N$ of finite support. Its **Gauss value** for $v$ and $c$ is

$$
 G(f)=\sup_t\left(v(a_t)\prod_{s\in\operatorname{supp}(t)}c(s)^{t(s)}\right).
$$

The product for the constant coefficient is $1$. The supremum is taken in the reals; when the weighted terms have no upper bound, its value is defined to be $0$, not $+\infty$. The weights need not be positive, and $v$ need not be an absolute value. No convergence or multiplicativity is asserted by this definition.

## Sources

- Xavier Caruso, Tristan Vaccon and Thibaut Verron, [*Gröbner bases over Tate algebras*](https://arxiv.org/pdf/1901.09574v1), arXiv:1901.09574v1 (28 January 2019), §2.1, Definition 2.1 and the paragraph giving the Gauss valuation, PDF p. 2, for the logarithmic form with finitely many variables, rational log-radii and convergent series over a complete discretely valued field.
- William Cherry, [*Lectures on Non-Archimedean Function Theory*](https://arxiv.org/pdf/0909.4509v1), arXiv:0909.4509v1 (24 September 2009), §2.2, p. 14, for the one-variable supremum with an absolute value and an analytic series. The convention for a family unbounded above is that of the pinned real supremum.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.gaussNorm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/GaussNorm.lean#L57 "MvPowerSeries.gaussNorm").

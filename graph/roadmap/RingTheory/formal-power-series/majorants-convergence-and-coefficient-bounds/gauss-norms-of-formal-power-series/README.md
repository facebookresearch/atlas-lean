# Gauss norms of formal power series

Let $R$ be a unital semiring, let $S$ be any set of variables, and take functions $v:R\to\mathbb R$ and $c:S\to\mathbb R$. For a formal power series $f$, write $a_t$ for the coefficient with exponent $t:S\to\mathbb N$ of finite support. Its **Gauss value** for $v$ and $c$ is

$$
 G(f)=\sup_t\left(v(a_t)\prod_{s\in\operatorname{supp}(t)}c(s)^{t(s)}\right).
$$

The product for the constant coefficient is $1$. The supremum is taken in the reals; when the weighted terms have no upper bound, its value is defined to be $0$, not $+\infty$. The weights need not be positive, and $v$ need not be an absolute value. No convergence or multiplicativity is asserted by this definition.

## Idea

A bound on all weighted coefficients need not be attained. In a product, several pairs contribute to each coefficient; equality of norms requires enough control to prevent cancellation.

Related reading: [Tate algebra and generalized polyradius Gauss norm](../../../../AlgebraicGeometry/nonarchimedean-geometry/affinoid-algebras-and-berkovich-spaces/berkovich-spaces/tate-algebra-and-gauss-norm.md), [Sum of a product of power series](../evaluation-of-products-and-reciprocals-under-geo/geometric-sum-mul.md).

## Statements

- [The weighted coefficient supremum of a formal series](weighted-supremum.md)
- [Boundedness of weighted coefficients](bounded-weights.md) — gives the boundedness hypothesis for the supremum.
- [Bounding an individual coefficient term by the Gauss value](coefficient-bound.md) — bounds a single term by the norm.
- [When a zero Gauss value detects the zero series](vanishing.md) — tests whether the norm detects zero.
- [The Gauss bound for a sum of formal series](ultrametric-addition.md) — controls sums of series.
- [The Gauss upper bound for a product of formal series](product-upper-bound.md) — gives the one-sided product estimate.
- [An exponent that attains the Gauss value](attaining-exponent.md) — separates attaining a maximum from having an upper bound.
- [The size of a coefficient with a strictly dominant convolution term](dominant-convolution-term.md) — isolates one contributing term.
- [Multiplicativity from a dominant pair of attaining exponents](multiplicativity.md) — identifies when the upper bound is sharp.

## Sources

- Kiran S. Kedlaya, [*Tate algebras (or, Commutative algebra revisited)*](https://kskedlaya.org/18.727/tate-algebras.pdf), MIT 18.727 (fall 2004, PDF dated 23 September 2004), pp. 1–2, in particular Lemma 1(c).
- Xavier Caruso, Tristan Vaccon and Thibaut Verron, [*Gröbner bases over Tate algebras*](https://arxiv.org/pdf/1901.09574v1), arXiv:1901.09574v1 (28 January 2019), §2.1, Definition 2.1 and Gauss valuation, PDF p. 2.

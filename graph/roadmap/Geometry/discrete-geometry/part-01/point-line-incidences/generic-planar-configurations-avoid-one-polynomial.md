# Planar configurations off one polynomial hypersurface are generic

Let $n\in\mathbb N$, set $I_n=\{i\in\mathbb N:i<n\}$, and write a configuration $P:I_n\to\mathbb R^2$ as $P(i)=(x_i,y_i)$, a point of $\mathbb R^{2n}$. Call $P$ generic if

1. it is in [general position](planar-halving-pair-count.md): it is injective and no three distinct labels have collinear points;
2. the first coordinates $x_i$ are pairwise distinct;
3. the slopes of the lines through different unordered pairs of labels are distinct;
4. for three distinct unordered pairs of labels, no point in the open segments of the first two pairs belongs to the closed segment of the third.

There is a nonzero polynomial $G_n$ with integer coefficients in the $2n$ variables $x_i,y_i$ such that every configuration $P$ with $G_n(P)\ne0$ is generic. Consequently the configurations that are not generic form a set of Lebesgue outer measure zero in $\mathbb R^{2n}$, and every neighbourhood of every configuration contains a generic one.

## Depends on

- [Planar halving-pair count](planar-halving-pair-count.md), for the orientation determinant and general position

## Proof depends on

- [Products of nonzero multivariate polynomials over a semiring without zero divisors](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/no-zero-divisors-in-polynomial-rings.md), for the product $G_n$ of nonzero factors
- [Nonzero polynomials over nondiscrete fields have Haar-null zero sets](../../../../MeasureTheory/lebesgue-measure/null-sets/zero-sets-of-polynomials/measure-set-of-eval-eq-zero-of-ne-zero.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md), for the positive measure of nonempty open sets

## Expansion

The statement and its proof are derived here. The polynomial $G_n$ is the product of the first-coordinate differences, the orientation determinants of the triples, the slope conditions for two disjoint pairs and the concurrency determinants of the lines through three pairwise disjoint pairs. As an integer is zero in $\mathbb R$ only if it is $0$, $G_n$ is also nonzero as a polynomial over $\mathbb R$, to which the theorem on zero sets applies. No further steps need pages.

## Sources

- J. Matoušek, *Lectures on Discrete Geometry*, Springer GTM 212 (2002), Ch. 1, §1.1, [DOI: 10.1007/978-1-4613-0039-7](https://doi.org/10.1007/978-1-4613-0039-7), for the background on general position.
- The statement in this form and its proof are derived here.

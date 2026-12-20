# Strong Lefschetz for two monomial powers

Let $K$ be a field of characteristic $p>2$, and let $a,b\ge 2$ be integers. In the
standard grading of $K[x,y]/(x^a,y^b)$, can one linear form have powers of maximal
rank between *every* pair of graded pieces in increasing degree? The answer can be
read off the base-$p$ digits of $a$ and $b$.

- [Testing strong Lefschetz with the sum of the two variables](strong-lefschetz-iff-x-add-x.md)
- [The prime-power remainder test](prime-power-remainders.md)
- [Strong Lefschetz in terms of the base-$p$ digits of two exponents](base-p-digits.md)

## Background

The monomials $x^u y^v$ with $0\le u<a$ and $0\le v<b$ give a basis of the quotient:
[monomial ideal membership](../../../ideals-and-constructions/gr-bner-bases/monomial-ideals/membership.md)
identifies the terms killed by the quotient. Thus the algebra is
[Artinian by finite dimensionality](../finite-dimensional-algebra-artinian.md).

For a different test, involving a characteristic-zero apolar algebra, see
[Higher Hessians detect strong Lefschetz elements](https://github.com/facebookresearch/atlas-lean/blob/2ba2e8a61b0f46ed8b69f87703cb99f52f6b27ee/graph/roadmap/Algebra/polynomials/mixed-partial-derivatives-of-polynomials/higher-hessian-lefschetz-test/strong-lefschetz-elements.md)
(not read; unverified).

## Sources

- Lisa Nicklasson, [*The strong Lefschetz property of monomial complete intersections in two variables*](https://doi.org/10.1007/s13348-017-0209-3), *Collectanea Mathematica* **69** (2018), no. 3, 359–375, Zbl 1423.13083. Numbering in [arXiv:1703.07970v1](https://arxiv.org/abs/1703.07970v1): Definition 2.1 and Theorem 2.2, p. 2; Theorem 3.2, p. 5; Proposition 3.6, p. 6; proof of Theorem 3.2, pp. 9–10 (not read; unverified).

# The signed determinant of simultaneous polynomial reduction

Let $R$ be an integral domain and let $f=f_1\cdots f_r$ be an ordered factorization into monic polynomials in $R[X]$. Put $d_i=\deg f_i$ and $d=\sum_{i=1}^r d_i$. Simultaneous reduction gives the $R$-linear map

$$\Psi_f:R[X]/(f)\longrightarrow\bigoplus_{i=1}^r R[X]/(f_i),\qquad [g]\longmapsto\bigl(g\bmod f_i\bigr)_{i=1}^r.$$

In the source, take the classes of $X^k$ for $0\le k<d$ in increasing order. In the target, concatenate the summands in the order $1,\ldots,r$; within summand $i$, take the classes of $X^k$ for $0\le k<d_i$ in increasing order. In these bases,

$$\det(\Psi_f)=\prod_{1\le i<j\le r}\operatorname{Res}(f_j,f_i).$$

This is the signed determinant in $R$. Each resultant takes the later factor as its first argument.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Every polynomial over a field has a splitting field](../../../FieldTheory/extensions-and-closure/splitting-field-existence.md), for evaluating at the roots after passing to a splitting field.
- [Generalized factorial matrices: decomposition, determinant and inverse](../../../LinearAlgebra/determinants-and-matrix-identities/generalized-factorial-matrices/pan-vandermonde-general.md), specifically the ordinary Vandermonde determinant on distinct complex roots in the integer specializations.
- [Determinant of a linear map](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md), for multiplicativity: in the chosen coordinates, full evaluation is blockwise evaluation composed with simultaneous reduction.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md), for the polynomial identity argument on the integer grid.

## Expansion

Formalize (A.17) with the resultant at the actual degrees of the two monic inputs. Compare the full evaluation matrix with the block evaluation matrices at distinct roots. Then specialize the identity in the coefficients of the generic monic factors, as in the proof of Theorem A.3, to cover repeated roots.

## Related results

- [Resultant as a Sylvester determinant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md), for the definition and argument order of the resultant.
- [The resultant of split monic polynomials is a product of root differences](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/product-of-differences-of-roots.md), for the root differences between two blocks.
- [The index of integral cyclotomic reduction is a product of gcds](https://github.com/facebookresearch/atlas-lean/blob/1e382fa88759fd63d714088e35d0bdb0ac8f0ee6/graph/roadmap/RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/integral-cyclotomic-remainder-map/additive-index.md), for the absolute determinant in the integral cyclotomic case.
- [A monic polynomial with independent coefficients](https://github.com/facebookresearch/atlas-lean/blob/f5861ab4cc2345418a431bf9987f1606c836ef60/graph/roadmap/RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/universal-factorization-rings/universal-monic-polynomial.md), for the generic monic polynomial used in specialization.
- [Chinese remainder theorem as an algebra isomorphism](quotient-inf-alg-equiv-pi-quotient.md), for the isomorphism under the separate hypothesis of pairwise comaximal ideals.

## Sources

- Kamalakshya Mahatab and Kannappan Sampath, [*Chinese remainder theorem for cyclotomic polynomials in $\mathbb Z[X]$*](https://doi.org/10.1016/j.jalgebra.2015.04.006), *Journal of Algebra* **435** (2015), 223–262. Locators refer to [arXiv:1401.7696v3](https://arxiv.org/abs/1401.7696v3), the version read: Appendix A, Theorem A.3, equation (A.17), pp. 31–32; see pp. 29–30 for the ordered power bases and Vandermonde calculation.

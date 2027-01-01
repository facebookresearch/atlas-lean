# Least generating degree for matrix semi-invariants

Let $K$ be an infinite field and $n,m\ge1$ integers. Write $X_1,\ldots,X_m$ for $n\times n$ matrices of independent variables. The ring $R(n,m)$ consists of the polynomials over $K$ in their $mn^2$ entries fixed by every substitution

$$(X_1,\ldots,X_m)\longmapsto(AX_1B^{-1},\ldots,AX_mB^{-1}),$$

where $A,B\in\mathrm{SL}_n(K)$ are matrices of determinant one. Use total degree in all entries, with each variable of degree one.

Let $\beta(n,m)$ denote the least nonnegative integer $b$ for which the homogeneous invariants of degrees at most $b$ generate $R(n,m)$ as a $K$-algebra.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Evaluation of a regular function at a point](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/aeval.md), for substitution in the entry variables.
- [The fixed subring of a group action](../../invariants-of-finite-groups/fixed-subring.md), using the general fixed-element definition in the remarks, without assuming that the group is finite.
- [Finitely generated algebra](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md), for generation over the coefficient field.

## Proof depends on

- The finite generation and grading of the invariant ring are the inputs for the existence of the minimum (Derksen and Makam, §1.1, p. 45).

## Expansion

Supply finite generation of this invariant algebra over every infinite field, not just the definition of finite generation. Separately show that the linear substitutions preserve the grading and that every homogeneous component of a fixed polynomial is fixed. Pass from a finite generating set to homogeneous generators and then justify taking the minimum of the nonempty set of degree bounds.

## Sources

- Harm Derksen and Visu Makam, [*Polynomial degree bounds for matrix semi-invariants*](https://doi.org/10.1016/j.aim.2017.01.018), *Advances in Mathematics* **310** (2017), 44–63, [journal copy on Derksen’s website](https://hderksen.sites.northeastern.edu/files/2020/12/A.I.a.54.pdf), §1.1 and Definition 1.1, p. 45, for the action, grading and least degree bound. The definition there uses invariants of bounded degree; the homogeneous convention uses the indicated grading.
- Harm Derksen and Visu Makam, [*Polynomial degree bounds for matrix semi-invariants*](https://arxiv.org/pdf/1512.03393v1), arXiv:1512.03393v1 (10 December 2015), §1.1 and Definition 1.1, p. 1, for the same notation.

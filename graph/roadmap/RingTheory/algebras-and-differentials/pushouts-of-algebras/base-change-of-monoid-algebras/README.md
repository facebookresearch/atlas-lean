# Base change of monoid algebras

An element of a monoid algebra is a finite sum of coefficients times symbols $[m]$. Multiplying two symbols uses the product of their labels. Changing scalars changes the coefficients without changing those labels. The first three results allow the original coefficients to lie in an algebra $B$ over the base $R$; the last three start with coefficients in $R$ itself.

## Tensoring the coefficient algebra

- [Changing coefficients in a monoid algebra by a tensor product](change-the-coefficient-algebra.md)
- [A pure tensor with a monoid-algebra sum](pure-tensor-with-a-monoid-sum.md)
- [Recovering a monomial with a pure tensor as its coefficient](recover-one-tensor-coefficient.md)

## Extending the base semiring

- [Extending scalars from the base semiring of a monoid algebra](extend-scalars-from-the-base.md)
- [Extending the coefficients of a finite monoid-algebra sum](extend-the-coefficients-of-a-sum.md)
- [Recovering a single term after extending scalars](recover-a-basis-symbol.md)

## Related results

- [Direct-sum coordinates preserve convolution](https://github.com/facebookresearch/atlas-lean/blob/5bc947b5211863f265b7b36d80889d52f3c2c83e/graph/roadmap/Algebra/graded-structures/monoid-algebras-as-graded-direct-sums/multiplication-in-external-coordinates.md)
- [Homogeneous components after extending the scalars](https://github.com/facebookresearch/atlas-lean/blob/4bc69d08520b10f2a642a5415dcd3a2fb2ce3476/graph/roadmap/Algebra/graded-structures/scalar-extension-of-graded-algebras/components-after-extending-scalars.md)
- [Tensoring distributes over an indexed direct sum](https://github.com/facebookresearch/atlas-lean/blob/1298d9c291564daeef9a4db099fac3d542983100/graph/roadmap/LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/direct-sums.md)
- [Tensoring with an algebra preserves a finite product of algebras](https://github.com/facebookresearch/atlas-lean/blob/03b8287b97960faf92b8b420625413278af75fe0/graph/roadmap/RingTheory/algebras-and-differentials/pushouts-of-algebras/base-change-of-finite-products-of-algebras/finite-product-equivalence.md)
- [Moving a right-factor ideal to the tensor product](https://github.com/facebookresearch/atlas-lean/blob/35c7edfadbe37eb05f9b3fca9a1ca36faaedc126/graph/roadmap/RingTheory/algebras-and-differentials/pushouts-of-algebras/quotients-of-tensor-factors-under-base-change/quotient-on-the-right.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Example (26.12), p. 159, for the basis symbols and their multiplication in the group algebra of a totally ordered abelian group over a field. The example is not a base-change theorem.

# Changing coefficients in a finite product of copies of the base

Let $R$ and $S$ be commutative semirings, with $S$ an $R$-algebra. Let $A$ be a unital associative semiring with compatible $R$- and $S$-algebra structures: restricting its $S$-scalars along $R\to S$ gives its specified $R$-scalars. Let $I$ be a finite index set with a given enumeration of its elements and decidable equality. Give $R^I=\prod_{i\in I}R$ and $A^I=\prod_{i\in I}A$ pointwise addition and multiplication. There is a canonical $S$-algebra isomorphism

$$A\otimes_R R^I\;\xrightarrow{\ \sim\ }\;A^I.$$

It compares the $i$th tensor coordinate with $A$ by the scalar action of $R$ on $A$. In particular, the products in this formula are Cartesian products, not tensor powers.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (8.6)(1)–(2), p. 49, for symmetry and the tensor-unit isomorphism for modules over a commutative ring; the finite product of scalar algebras is the pinned construction.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.TensorProduct.piScalarRight](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Pi.lean#L61 "Algebra.TensorProduct.piScalarRight").

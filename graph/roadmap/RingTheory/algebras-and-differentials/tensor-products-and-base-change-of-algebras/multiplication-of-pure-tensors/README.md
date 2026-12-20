# Multiplication of pure tensors

Let $R$ be a commutative semiring and let $A,B$ be $R$-modules whose additive commutative monoids have distributive multiplication with absorbing zero. The multiplications need not be associative or unital. Suppose scalars can be moved from either factor of a product to the product itself in both $A$ and $B$. In $A\otimes_R B$, one has $(a\otimes b)(c\otimes d)=ac\otimes bd$ for all $a,c\in A$, $b,d\in B$.

## Idea

Bilinearity extends multiplication from generators to general tensors. On the generators themselves one multiplies within each factor, without interchanging elements in either factor.

## Statements

- [The product of two elementary tensors (`Algebra.TensorProduct.tmul_mul_tmul`)](the-product-of-two-elementary-tensors.md)
- [Coordinatewise products of indexed elementary tensors (`PiTensorProduct.mul_tprod_tprod`)](coordinatewise-products-of-indexed-elementary-te.md) — This gives the indexed version of the two-factor multiplication rule.

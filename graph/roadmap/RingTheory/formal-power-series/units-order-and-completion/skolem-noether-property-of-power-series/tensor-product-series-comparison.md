# Tensoring the test algebra with a power series algebra

Let $F$ be a field, $R$ a finite-dimensional central simple $F$-algebra, and $S$ a unital associative $F$-algebra. Here central means that the center of $R$ is $F\cdot 1_R$. Tensor products are over $F$, with multiplication $(r\otimes a)(s\otimes b)=rs\otimes ab$. For a coefficient algebra $B$, the series in $B[[\xi]]$ are indexed by the nonnegative integers, $\xi$ commutes with all coefficients, and the coefficient of degree $n$ in the product of series with coefficients $a_i$ and $b_j$ is $\sum_{i+j=n}a_i b_j$. There is a unital $F$-algebra isomorphism $R\otimes_F S[[\xi]]\to (R\otimes_F S)[[\xi]]$ given on pure tensors by

$$
r\otimes\left(\sum_{n\ge 0}s_n\xi^n\right)\longmapsto \sum_{n\ge 0}(r\otimes s_n)\xi^n.
$$

## Depends on

- [Simplicity of a ring and its two-sided ideals](../../../../Algebra/associative-algebras/simple-and-semisimple-rings/simple-ring.md)
- [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Proof depends on

None.

## Sources

- Matej Brešar, Christoph Hanselka, Igor Klep and Jurij Volčič, Skolem–Noether algebras, Journal of Algebra 498 (2018), 294–314, DOI 10.1016/j.jalgebra.2017.11.045; arXiv:1706.08976v1, proof of Theorem 9.1, opening of the forward implication, p. 18.

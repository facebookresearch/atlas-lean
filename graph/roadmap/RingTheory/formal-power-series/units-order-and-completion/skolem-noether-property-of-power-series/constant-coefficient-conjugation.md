# Conjugation descends to the constant coefficient

Let $F$ be a field, $R$ a finite-dimensional simple $F$-algebra with center $F\cdot 1_R$, and $S$ a unital associative $F$-algebra. Put $A=R\otimes_F S$, with multiplication $(r\otimes a)(s\otimes b)=rs\otimes ab$. Let $A[[\xi]]$ consist of formal sums $\sum_{n\ge 0}a_n\xi^n$, with $n$ a nonnegative integer, $a_n\in A$, and $\xi$ commuting with every coefficient. Addition is coefficientwise, and the product of series with coefficients $a_i$ and $b_j$ has degree-$n$ coefficient $\sum_{i+j=n}a_i b_j$, summed over nonnegative $i,j$. Write $j(x)=x\otimes 1_S$, viewed as a constant series in products in $A[[\xi]]$. Suppose a unital $F$-algebra homomorphism $\Phi:R\to A[[\xi]]$ satisfies $\Phi(x)=c j(x)c^{-1}$ for all $x\in R$, for a unit $c\in A[[\xi]]$. If $b$ is the constant coefficient of $c$, then $b$ is a unit of $A$ with inverse equal to the constant coefficient of $c^{-1}$, and

$$
\Phi(x)_0=b j(x)b^{-1}\qquad\text{for every }x\in R,
$$

where the subscript $0$ denotes the coefficient of degree zero. In particular, if $\Phi$ is obtained from a homomorphism $R\to A$ by taking constant series, this formula gives conjugation for that original homomorphism.

## Depends on

- [Simplicity of a ring and its two-sided ideals](../../../../Algebra/associative-algebras/simple-and-semisimple-rings/simple-ring.md)
- [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Proof depends on

None.

## Sources

- Matej Brešar, Christoph Hanselka, Igor Klep and Jurij Volčič, Skolem–Noether algebras, Journal of Algebra 498 (2018), 294–314, DOI 10.1016/j.jalgebra.2017.11.045; arXiv:1706.08976v1, proof of Theorem 9.1, reverse implication by retraction, p. 19.

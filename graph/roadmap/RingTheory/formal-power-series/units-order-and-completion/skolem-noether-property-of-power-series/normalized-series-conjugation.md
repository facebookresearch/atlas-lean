# Conjugation of a normalized power series homomorphism

Let $F$ be a field, $R$ a finite-dimensional simple $F$-algebra with center $F\cdot 1_R$, and $S$ a unital associative $F$-algebra. Assume that every $F$-linear map $f:R\to R$ admits an expression $f(x)=\sum_{i=1}^{m}u_i x v_i$ for all $x\in R$, with some integer $m\ge 1$ and elements $u_i,v_i\in R$ for $1\le i\le m$. Set $A=R\otimes_F S$, with multiplication $(r\otimes a)(s\otimes b)=rs\otimes ab$. Let $A[[\xi]]$ consist of formal sums $\sum_{n\ge 0}a_n\xi^n$, with $n$ a nonnegative integer, $a_n\in A$, and $\xi$ commuting with every coefficient. Addition is coefficientwise, and the product of series with coefficients $a_i$ and $b_j$ has degree-$n$ coefficient $\sum_{i+j=n}a_i b_j$, summed over nonnegative $i,j$. Write $j(x)=x\otimes 1_S$ and regard elements of $A$ as constant series in $A[[\xi]]$. Suppose a unital $F$-algebra homomorphism $\Phi:R\to A[[\xi]]$ has constant coefficient $a j(x)a^{-1}$ at each $x\in R$, for some unit $a\in A$. Set $\psi(x)=a^{-1}\Phi(x)a$, so the constant coefficient of $\psi(x)$ is $j(x)$. Choose an $F$-basis $r_1,\ldots,r_d$ of $R$, where $d=\dim_F R$, with $1_R=\sum_{k=1}^{d}\lambda_k r_k$, where $\lambda_k\in F$ and $\lambda_1\ne 0$; such an ordering exists because $1_R\ne 0$. Then there is a unit $c\in A[[\xi]]$ with constant coefficient $\lambda_1 1_A$ such that

$$
\psi(x)=c j(x)c^{-1}\qquad\text{for every }x\in R.
$$

Thus $ac$ conjugates the standard inclusion to $\Phi$.

## Depends on

- [Simplicity of a ring and its two-sided ideals](../../../../Algebra/associative-algebras/simple-and-semisimple-rings/simple-ring.md)
- [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Proof depends on

- [Tensoring the test algebra with a power series algebra](tensor-product-series-comparison.md)
- [Basis intertwiners for a tensor product homomorphism](basis-intertwiners.md)
- [Units of the power series ring](../unit-criterion.md)

## Sources

- Matej Brešar, Christoph Hanselka, Igor Klep and Jurij Volčič, Skolem–Noether algebras, Journal of Algebra 498 (2018), 294–314, DOI 10.1016/j.jalgebra.2017.11.045; arXiv:1706.08976v1, proof of Theorem 9.1, normalization and (9.1)–(9.3), pp. 18–19.

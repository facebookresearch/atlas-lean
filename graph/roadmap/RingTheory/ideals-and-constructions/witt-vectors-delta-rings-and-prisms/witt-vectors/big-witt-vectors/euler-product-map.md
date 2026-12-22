# The Euler-product map on big Witt vectors

Let $A$ be a commutative ring with identity. Write $W(A)$ for the big Witt
ring on **all** positive integers and $\Gamma(A)=1+tA[[t]]$ for the abelian
group of formal power series with constant coefficient $1$ under ordinary
multiplication.

The construction attributed to Hesselholt assigns to a Witt vector
$a=(a_d)_{d\ge 1}$ the series

$$
\gamma_A(a)=\prod_{d\ge 1}(1-a_dt^d)^{-1}\quad\text{in }\Gamma(A).
$$

Each inverse is a multiplicative inverse in $A[[t]]$. The product is formal:
to specify the coefficient of $t^m$ for an integer $m\ge 0$, take that
coefficient in the product over $1\le d\le m$. At $m=0$ this is the empty
product $1$.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [The big Witt ring determined by its ghost polynomials](../binomial-rings-and-integer-valued-polynomials/big-witt-ring-and-ghost-components.md)
- [Abelian group](../../../../../GroupTheory/group-basics/abelian-group.md)
- [Units of the power series ring](../../../../formal-power-series/units-order-and-completion/unit-criterion.md)

## Proof depends on

- [Coefficientwise convergence of formal products](formal-products.md), with discrete coefficients and $f_d=(1-a_dt^d)^{-1}-1$
- [Formal geometric series with zero constant coefficient](../../../../formal-power-series/majorants-convergence-and-coefficient-bounds/formal-geometric-series.md), for the factors with argument $a_dt^d$

## Sources

- Lars Hesselholt, *The big de Rham–Witt complex*, *Acta Mathematica* **214** (2015), no. 1, 135–207, DOI `10.1007/s11511-015-0124-y`. [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3), §1, Proposition 1.14 and its proof, pp. 14–15 (not read; unverified).

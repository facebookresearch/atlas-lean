# Geometric-type cluster algebra with invertible frozen variables

Let $K$ be $\mathbb Z$ or a field of characteristic zero. A seed consists of $n$ exchangeable variables $x_1,\ldots,x_n$, $m$ frozen variables $x_{n+1},\ldots,x_{n+m}$ and an integer matrix $B=(b_{ri})$ of size $(n+m)\times n$ with skew-symmetrizable top $n\times n$ block. Both $n$ and $m$ may be zero. The variables are jointly algebraically independent over $K$. Work in the rational function field in these variables over $\operatorname{Frac}(K)$. Simultaneous relabelling of variables and matrix indices within the two types of variables is immaterial.

For $1\le i\le n$ the exchange polynomial is

$$
f_i=\prod_{1\le r\le n+m,\ b_{ri}>0} x_r^{b_{ri}}
   +\prod_{1\le r\le n+m,\ b_{ri}<0} x_r^{-b_{ri}},
$$

where an empty product is $1$. Mutation at $i$ replaces only $x_i$ by $f_i/x_i$ and updates the matrix by

$$
b'_{rs}=\begin{cases}
-b_{rs} & r=i\text{ or }s=i,\\
b_{rs}+(|b_{ri}|b_{is}+b_{ri}|b_{is}|)/2 & \text{otherwise}.
\end{cases}
$$

The cluster algebra $A$ is the subalgebra generated over $K[x_{n+1}^{\pm1},\ldots,x_{n+m}^{\pm1}]$ by the exchangeable variables in all seeds reached by finitely many mutations, including the starting seed. An exchangeable index is *isolated* when its column of $B$ is zero: it has no neighbor, frozen or exchangeable, in the associated ice quiver.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Embedding in the field of fractions](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md)
- [Algebraic independence, commutative-ring version in the Remarks](../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md): evaluation at $x_1,\ldots,x_{n+m}$ is injective on the polynomial ring over $K$ in the corresponding number of variables.
- [Skew-symmetrizable integer matrix](../seed-mutation-and-the-laurent-phenomenon/is-skew-symmetrizable.md)

## Sources

- A. Garcia Elsener, P. Lampe and D. Smertnig, [*Factoriality and class groups of cluster algebras*](https://doi.org/10.1016/j.aim.2019.106858), *Advances in Mathematics* **358** (2019), 106858. Locations in [arXiv:1712.06512v3](https://arxiv.org/pdf/1712.06512v3): §1, pp. 3–5, especially Definitions 1.2, 1.4 and 1.7–1.10, and Remark 1.13, p. 6.

# Straightening does not decrease shape

Fix $K$, $m$, $n$, $X$, $R$, bitableaux, shapes and standard bitableaux as on [the definitions of standard bitableaux](standard-bitableaux.md), with $K$ a [field](../../../../Algebra/rings-and-fields/field.md).

For a shape $\sigma=(s_1,\dots,s_u)$, extended by $0$s, set

$$\alpha_k(\sigma)=\sum_{i\le k}s_i.$$

Define $\sigma\le\tau$ when $\alpha_k(\sigma)\le\alpha_k(\tau)$ for all $k\ge1$.

Let $\Delta$ be a bitableau and let $\sum x_\Sigma\Sigma$ be its standard representation as a $K$-linear combination of standard bitableaux. Every $\Sigma$ with $x_\Sigma\ne0$ satisfies $|\Delta|\le|\Sigma|$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md), for the $K$-linear combination.
- [Minors, shapes and standard bitableaux](standard-bitableaux.md)
- [The straightening law for standard bitableaux](straightening-standard-products.md), for the standard representation.

## Proof depends on

- [The straightening law for standard bitableaux](straightening-standard-products.md), for Theorem 1.1(b) and (c).

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §1, discussion after Remark 1.4, p. 8 (straightening does not decrease shape).
- Book chapter: [*Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66](https://doi.org/10.1007/978-94-007-1092-4_2) (not read; unverified).

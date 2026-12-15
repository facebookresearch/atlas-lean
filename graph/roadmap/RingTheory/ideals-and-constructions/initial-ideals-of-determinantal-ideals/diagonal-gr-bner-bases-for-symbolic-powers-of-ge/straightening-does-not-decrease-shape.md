# Straightening does not decrease shape

Fix $K$, $m$, $n$, $X$, $R$, bitableaux, shapes and standard bitableaux as on [the straightening law](straightening-law.md), with $K$ a [field](../../../../Algebra/rings-and-fields/field.md).

For a shape $\sigma=(s_1,\dots,s_u)$, extended by $0$s, set

$$\alpha_k(\sigma)=\sum_{i\le k}s_i.$$

Define $\sigma\le\tau$ when $\alpha_k(\sigma)\le\alpha_k(\tau)$ for all $k\ge1$.

Let $\Delta$ be a bitableau and let $\sum x_\Sigma\Sigma$ be its standard representation as a $K$-linear combination of standard bitableaux (Theorem 1.1). Every $\Sigma$ with $x_\Sigma\ne0$ satisfies $|\Delta|\le|\Sigma|$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md), for the $K$-linear combination.
- [The straightening law for standard bitableaux](straightening-law.md), for bitableaux, shapes and the standard representation.

## Proof depends on

- [The straightening law for standard bitableaux](straightening-law.md), for Theorem 1.1(b) and (c).

## Expansion

- Prove that straightening does not decrease shape, from Theorem 1.1(b) and (c) (asserted in Bruns–Conca, §1, after Remark 1.4).

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §1, discussion after Remark 1.4 (straightening does not decrease shape). Published in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66.

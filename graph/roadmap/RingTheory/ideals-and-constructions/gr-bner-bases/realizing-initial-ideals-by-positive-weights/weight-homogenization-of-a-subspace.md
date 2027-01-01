# Weight homogenization of a polynomial subspace

Let $K$ be a field, $R=K[x_1,\ldots,x_n]$ and $S=R[t]$. Fix positive integer weights $a=(a_1,\ldots,a_n)$ and write $w(x^u)=\sum_i a_i u_i$. For a $K$-linear subspace $V\subseteq R$, its **weight homogenization** is

$$
H_a(V)=\operatorname{span}_{K[t]}\{f^{\mathrm h}: f\in V,\ f\ne0\}\subseteq S,
$$

where $f^{\mathrm h}$ denotes weight homogenization using $t$. The generators range over the whole subspace, not just a chosen basis. For $V=0$ the generating set is empty and the span is zero.

## Depends on

- [Weight homogenization of a polynomial](weight-homogenization-of-a-polynomial.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)

## Proof depends on

None; this is a definition.

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals: An introduction*](https://www.home.uni-osnabrueck.de/wbruns/brunsw/pdf-article/BrunsConca_2003.pdf), in *Commutative Algebra, Singularities and Computer Algebra* (Kluwer, 2003), 9–66, §3, the definition of the homogenized subspace just after (2), p. 27.

# Diophantine maps

Let $R_1$ and $R_2$ be sets with interpretations of languages $L_1$ and $L_2$, respectively, each with a constant $0$ and equality as in Eggink’s conventions. A map $d:R_1\to R_2$ is **Diophantine** if, for every arity $k$ and every $L_1$-Diophantine set $S\subseteq R_1^k$, its coordinatewise image

$$
d(S)=\{(d(x_1),\ldots,d(x_k)):(x_1,\ldots,x_k)\in S\}
$$

is $L_2$-Diophantine in $R_2^k$.

Here a set is Diophantine in its interpreted language if an existentially quantified finite conjunction of basic formulas defines it. A basic formula applies a relation symbol, possibly equality, to terms of the language. In the ring languages used here the basic formulas are equalities of ring terms.

## Depends on

- [Finite systems of equations in a ring with named constants](systems-of-ring-equations.md)

## Proof depends on

None.

## Sources

- A. Eggink, [“Hilbert’s tenth problem for some noncommutative rings”](https://doi.org/10.1016/j.apal.2026.103745), *Annals of Pure and Applied Logic* 177 (2026), article 103745. Version read and numbered here: [arXiv:2410.03485v1](https://arxiv.org/abs/2410.03485v1), §3 (language conventions), Definitions 5.0.1 (Diophantine sets) and 5.0.3 (Diophantine maps).

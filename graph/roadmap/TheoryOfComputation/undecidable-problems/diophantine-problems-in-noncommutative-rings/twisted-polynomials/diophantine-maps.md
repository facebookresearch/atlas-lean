# Diophantine maps

Let $R_1$ and $R_2$ be sets with interpretations of languages $L_1$ and $L_2$, respectively, each with a constant $0$ and equality as in Eggink’s conventions. A map $d:R_1\to R_2$ is **Diophantine** if, for every arity $k$ and every $L_1$-Diophantine set $S\subseteq R_1^k$, its coordinatewise image

$$
d(S)=\{(d(x_1),\ldots,d(x_k)):(x_1,\ldots,x_k)\in S\}
$$

is $L_2$-Diophantine in $R_2^k$.

For example, when $L_1$ and $L_2$ are ring languages with named constants, the Diophantine sets in the definition are given by [finite systems of ring equations](systems-of-ring-equations.md) with existentially quantified auxiliary variables.

## Depends on

- [Diophantine sets in an interpreted language](diophantine-sets-in-an-interpreted-language.md)

## Proof depends on

None.

## Sources

- A. Eggink, [“Hilbert’s tenth problem for some noncommutative rings”](https://doi.org/10.1016/j.apal.2026.103745), *Annals of Pure and Applied Logic* 177 (2026), article 103745. Version read and numbered here: [arXiv:2410.03485v1](https://arxiv.org/abs/2410.03485v1), §3 (language conventions), Definitions 5.0.1 (Diophantine sets) and 5.0.3 (Diophantine maps).

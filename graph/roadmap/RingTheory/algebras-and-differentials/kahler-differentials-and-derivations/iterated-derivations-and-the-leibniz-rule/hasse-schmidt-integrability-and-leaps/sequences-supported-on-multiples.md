# A sequence supported on the multiples of an integer is a spaced sequence

Let $k$ be a commutative ring, $A$ a commutative $k$-algebra, and $e,m\ge1$ integers. Let $D$ be a [Hasse–Schmidt derivation](higher-derivations.md) of $A$ over $k$ of length $em$ such that $D_u=0$ for every integer $1\le u\le em$ not divisible by $e$. Then the maps

$$E_j=D_{ej}\qquad(0\le j\le m)$$

form a Hasse–Schmidt derivation $E$ of length $m$, and $D$ is the sequence obtained from $E$ by [replacing $t$ by $t^e$](changes-of-parameter.md). If $I$ is an ideal of $A$ and $D_u(I)\subseteq I$ for an index $u=ej$, then $E_j(I)\subseteq I$.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md)

## Proof depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md), for the product identity at the indices $ej$

## Expansion

First compare the statement with the cited lemma. The proof given with this page uses only the product identity.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §1, Lemma 1.12, pp. 4–5, for $e>1$; the case $e=1$ is trivial. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.

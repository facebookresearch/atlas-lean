# Units modulo a divisor lift to units in a principal ideal domain

Let $R$ be a [principal ideal domain](../../factorization-domains/principal-ideal-ring.md), let $N\in R$ with $N\ne0$, and let $g$ be a divisor of $N$. Then the reduction

$$
\bigl(R/(N)\bigr)^\times\longrightarrow\bigl(R/(g)\bigr)^\times
$$

is surjective. If $R/(N)$ is finite, each unit of $R/(g)$ has exactly

$$
\frac{\bigl|(R/(N))^\times\bigr|}{\bigl|(R/(g))^\times\bigr|}
$$

lifts to a unit of $R/(N)$.

## Depends on

- [Principal ideal ring and principal ideal domain](../../factorization-domains/principal-ideal-ring.md)
- [Quotient ring of a commutative ring by an ideal](../ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [Every principal ideal domain is a unique factorization domain](../../factorization-domains/principal-ideal-domain-is-unique-factorization-domain.md), for the finitely many prime divisors of $N$
- [Chinese remainder theorem for pairwise comaximal ideals](../ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md)

## Expansion

The proof changes a representative by a multiple of $g$, so that no prime divisor of $N$ divides it. In Mathlib the case $R=\mathbb Z$ is `ZMod.unitsMap_surjective`.

## Sources

- Arpan Chandra Mazumder, Giorgos Kapetanakis and Dhiren Kumar Basnet, *Normal and primitive normal elements with prescribed traces in intermediate extensions of finite fields*, Finite Fields and Their Applications **110** (2026), article 102745, DOI `10.1016/j.ffa.2025.102745`; in [arXiv:2510.14840v1](https://arxiv.org/abs/2510.14840v1), Lemma 3.3, p. 6, for $R=\mathbb F_q[X]$ and $N=X^m-1$, as background.

The statement in this form and its proof are derived here.

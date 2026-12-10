# A group of order p²q has a normal Sylow subgroup

Let $p$ and $q$ be distinct primes and $G$ a group of order $p^2 q$.

1. If $p > q$, then $G$ has a normal Sylow $p$-subgroup.
2. If $q > p$ and $|G| \ne 12$, then $G$ has a normal Sylow $q$-subgroup.
3. If $|G| = 12$ (that is, $p = 2$ and $q = 3$), then $G$ has a normal Sylow $2$-subgroup or a normal Sylow $3$-subgroup.

## Depends on

- [Sylow p-subgroup: a maximal p-subgroup](../sylow-theorems/sylow-subgroup.md), for Sylow subgroups
- [Normal subgroup](../../group-basics/normal-subgroup.md), for their normality

## Proof depends on

- [The number of Sylow p-subgroups divides the index of a Sylow p-subgroup](../sylow-theorems/number-of-sylow-subgroups-divides-the-index.md), for $n_p \mid q$ and $n_q \mid p^2$
- [The number of Sylow p-subgroups is congruent to 1 modulo p](../sylow-theorems/number-of-sylow-subgroups-is-congruent-to-one.md): for $p > q$ this forces $n_p = 1$; for $q > p$ it excludes $n_q = p$, and $n_q = p^2$ would give $p \equiv -1 \pmod q$, so $q = p + 1$, which happens only for $p = 2$, $q = 3$
- [A unique Sylow p-subgroup is normal](../sylow-theorems/a-unique-sylow-subgroup-is-normal.md), to turn $n_p = 1$ or $n_q = 1$ into normality
- [A group of order 12 has a normal Sylow 2-subgroup or a normal Sylow 3-subgroup](groups-of-order-twelve-have-a-normal-sylow-subgroup.md), for the case $|G| = 12$

## Sources

- K. Conrad, *Consequences of the Sylow theorems*, expository note, PDF of 8 November 2026, <https://kconrad.math.uconn.edu/blurbs/grouptheory/sylowapp.pdf>, Theorem 5.14, p. 10.

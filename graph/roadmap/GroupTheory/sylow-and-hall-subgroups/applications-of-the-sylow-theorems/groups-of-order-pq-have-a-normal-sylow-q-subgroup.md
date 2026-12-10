# A group of order pq with p < q has a normal Sylow q-subgroup

Let $p < q$ be primes and $G$ a group of order $pq$. Then $G$ has a normal Sylow $q$-subgroup.

No congruence condition between $p$ and $q$ is assumed. When $p$ does not divide $q - 1$, the group is moreover cyclic: [A group of order pq with p not dividing q − 1 is cyclic](groups-of-order-pq-with-p-not-dividing-q-minus-one-are-cyclic.md).

## Depends on

- [Sylow p-subgroup: a maximal p-subgroup](../sylow-theorems/sylow-subgroup.md), for the Sylow $q$-subgroup
- [Normal subgroup](../../group-basics/normal-subgroup.md), for its normality

## Proof depends on

- [The number of Sylow p-subgroups divides the index of a Sylow p-subgroup](../sylow-theorems/number-of-sylow-subgroups-divides-the-index.md), for $n_q \mid p$
- [The number of Sylow p-subgroups is congruent to 1 modulo p](../sylow-theorems/number-of-sylow-subgroups-is-congruent-to-one.md), for $n_q \equiv 1 \pmod q$, which with $1 < p < q$ excludes $n_q = p$
- [A unique Sylow p-subgroup is normal](../sylow-theorems/a-unique-sylow-subgroup-is-normal.md), since $n_q = 1$

## Sources

- K. Conrad, *Consequences of the Sylow theorems*, expository note, PDF of 8 November 2026, <https://kconrad.math.uconn.edu/blurbs/grouptheory/sylowapp.pdf>, Theorem 5.2, p. 7, with the count $n_q = 1$ from the proof of Theorem 4.5, p. 6.
- T. W. Judson, *Abstract Algebra: Theory and Applications*, Chapter 15 (The Sylow Theorems), Section 15.2 (Examples and Applications), the theorem on groups of order $pq$ for distinct primes $p < q$, which also states that such a group has exactly one subgroup of order $q$ and is not simple; read in the author's source of the book, <https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/sylow.xml>.

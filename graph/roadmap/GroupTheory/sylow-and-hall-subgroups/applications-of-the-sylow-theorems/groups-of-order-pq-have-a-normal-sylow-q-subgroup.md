# A group of order pq with p < q has a normal Sylow q-subgroup

Let $p < q$ be primes and $G$ a group of order $pq$. Then $G$ has a normal Sylow $q$-subgroup.

## Depends on

- [Sylow p-subgroup: a maximal p-subgroup](../sylow-theorems/sylow-subgroup.md), for the Sylow $q$-subgroup
- [Normal subgroup](../../group-basics/normal-subgroup.md), for its normality

## Proof depends on

- [The number of Sylow p-subgroups divides the index of a Sylow p-subgroup](../sylow-theorems/number-of-sylow-subgroups-divides-the-index.md), for $n_q \mid p$
- [The number of Sylow p-subgroups is congruent to 1 modulo p](../sylow-theorems/number-of-sylow-subgroups-is-congruent-to-one.md), for $n_q \equiv 1 \pmod q$, which with $1 < p < q$ excludes $n_q = p$
- [A unique Sylow p-subgroup is normal](../sylow-theorems/a-unique-sylow-subgroup-is-normal.md), since $n_q = 1$

## Remarks

The source's claims beyond the statement above. "Hence, $G$ cannot be simple." (Judson, Section 15.2, first theorem of the section.) Judson's theorem also states that $G$ is cyclic when $q \not\equiv 1 \pmod p$, which is [A group of order pq with p not dividing q − 1 is cyclic](groups-of-order-pq-with-p-not-dividing-q-minus-one-are-cyclic.md).

## Sources

- K. Conrad, *Consequences of the Sylow theorems*, expository note, PDF of 8 November 2026, <https://kconrad.math.uconn.edu/blurbs/grouptheory/sylowapp.pdf>, Theorem 5.2, p. 7, with the count $n_q = 1$ from the proof of Theorem 4.5, p. 6.
- T. W. Judson, *Abstract Algebra: Theory and Applications*, Chapter 15 (The Sylow Theorems), Section 15.2 (Examples and Applications), first theorem of the section (identifier sylow-theorem-pq-cyclic, lines 401–437 of the file), whose first two sentences state that for distinct primes $p < q$ every group of order $pq$ has exactly one subgroup of order $q$, that this subgroup is normal, and that the group is not simple; read in the author's own source repository of the book at a fixed commit, <https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/sylow.xml#L401-L437>.

# A nontrivial finite group is solvable exactly when each nontrivial quotient has a nontrivial abelian normal subgroup

Let $G$ be a nontrivial finite group. Then $G$ is [solvable](../solvable-group.md) if and only if, for every [normal subgroup](../../group-basics/normal-subgroup.md) $N \ne G$, the [quotient group](../../group-basics/quotient-group.md) $G/N$ has a nontrivial abelian normal subgroup.

## Depends on

- [Solvable group](../solvable-group.md), for solvability
- [Normal subgroup](../../group-basics/normal-subgroup.md), for $N$ and for the abelian normal subgroups
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md), for the quotients $G/N$
- [Abelian group](../../group-basics/abelian-group.md), for the abelian normal subgroups

## Proof depends on

- [A nontrivial normal subgroup of a solvable group contains a nontrivial abelian normal subgroup](nontrivial-normal-subgroup-of-solvable-group-contains-abelian-normal-subgroup.md), for the forward direction
- [Surjective images of solvable groups are solvable](surjective-images-of-solvable-groups-are-solvable.md), since the quotients of $G$ are solvable
- [First isomorphism theorem for groups](../../group-basics/first-isomorphism-groups.md): composing two quotient maps gives a surjection from $G$, so every quotient of $G/N$ is isomorphic to a quotient of $G$
- [A group is solvable exactly when it has a subnormal series with abelian factors](a-group-is-solvable-exactly-when-it-has-a-subnormal-series-with-abelian-factors.md), since the abelian normal subgroup is solvable by its one-factor series
- [An extension of solvable groups is solvable](an-extension-of-solvable-groups-is-solvable.md), for the converse by induction on $|G|$

## Sources

- K. Conrad, *Subgroup series I*, author’s PDF generated 18 June 2025, <https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf>, Theorem 5.20 (first item), p. 19, with its proof on pp. 19–20.
- K. Conrad, *Subgroup series II*, author’s PDF generated 24 November 2024, <https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries2.pdf>, Corollary 2.7, p. 3, with its proof on pp. 3–4.

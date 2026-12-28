# The domino problem is undecidable on Baumslag-Solitar groups

For all positive integers $m$ and $n$, no algorithm decides whether a given finite set of Wang tiles admits a valid tiling of
the Baumslag–Solitar group $BS(m, n)$.

For nonzero integers $m, n$ the *Baumslag–Solitar group* is the two-generator one-relator group

$$
BS(m, n) = \langle a, b \mid a^m b = b a^n \rangle ;
$$

$BS(1, 1) \cong \mathbb{Z}^2$, and $BS(-m, -n) \cong BS(m, n)$.

**Theorem.** For all integers $m, n \ge 1$, the
[domino problem](wang-tilings-of-finitely-generated-groups-and-th.md) on $BS(m, n)$, with Wang tiles on the generators
$\{a, b\}$, is undecidable.

Here $m$ and $n$ are fixed and the input is the tile set. The groups $BS(m, n)$ have decidable word problem, being one-relator
groups, and most of them are not residually finite, hence not virtually free, so neither of the general criteria in the
definition settles their domino problem.

## Depends on

- [Wang tilings of finitely generated groups and the domino problem](wang-tilings-of-finitely-generated-groups-and-th.md)
- [Group](../../../../GroupTheory/group-basics/group.md)
- [Baumslag–Solitar groups](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/baumslag-solitar-group.md), where $b^{-1}$ takes the place of $b$
- [One-relator group](../../../../GroupTheory/presentations-and-decision-problems/coherence-of-one-relator-groups/one-relator-group.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Mortality of rational piecewise-affine maps is undecidable](mortality-of-rational-piecewise-affine-maps-is-undecidable.md)
- [Local rules on a Baumslag–Solitar group that follow orbits of rational affine maps](local-rules-on-baumslag-solitar-groups-for-affine-maps.md)
- [Wang tilings of finitely generated groups and the domino problem](wang-tilings-of-finitely-generated-groups-and-th.md): finitely many allowed patterns convert to an equivalent Wang tile set

## Remarks

The source's claims beyond the statement above.

- The source states that the case $n<0$ is analogous.
- The construction also gives tile sets on $BS(m,n)$ that admit valid tilings but no computable one (Theorem 10).

## Sources

- N. Aubrun and J. Kari, "Tiling problems on Baumslag-Solitar groups", in *Machines, Computations and Universality (MCU 2013)*, Electronic Proceedings in Theoretical Computer Science 128, pp. 35–46, 2013, doi:10.4204/EPTCS.128.12; numbering of the version arXiv:1309.1266v1: Theorem 9 (undecidability) and Theorem 10 (arecursive tile sets) of Section 4, Theorem 8 (weakly aperiodic tile sets) of Section 3, and Section 2 (Baumslag–Solitar groups and their Cayley graphs).

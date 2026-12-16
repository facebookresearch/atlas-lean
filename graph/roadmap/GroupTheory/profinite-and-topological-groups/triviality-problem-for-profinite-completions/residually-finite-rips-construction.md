# Algorithmic residually finite Rips construction

An algorithm takes a [finite presentation](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) of a [group](../../group-basics/group.md) $G$ and outputs a finite presentation of a [residually finite](../profinite-groups-and-residual-finiteness/residually-finite-group.md), torsion-free, [hyperbolic group](../../../Geometry/geometric-group-theory/hyperbolic-groups/is-hyperbolic.md) $\Gamma$ such that there exists a short exact sequence

$$
1\to N\to\Gamma\to G\to1,
$$

where $N$ is a $2$-generator group.

## Depends on

- [Group](../../group-basics/group.md)
- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Residually finite group](../profinite-groups-and-residual-finiteness/residually-finite-group.md)
- [Word-hyperbolic groups](../../../Geometry/geometric-group-theory/hyperbolic-groups/is-hyperbolic.md)

## Proof depends on

- [Agol's Virtual Special Theorem](../../../Geometry/geometric-group-theory/cat-0-groups/cube-complexes/agol-virtual-special-theorem.md)
- [Linearity and quasiconvex subgroup separability of virtually special groups](../../../Geometry/geometric-group-theory/cat-0-groups/cube-complexes/virtually-special-groups-and-separability.md)

## Expansion

- Define the metric small cancellation condition $C'(1/6)$ for a group presentation: after replacing the relators by all cyclic permutations of the cyclically reduced relators and their inverses, every piece, that is, every common prefix of two distinct such words, has length less than one sixth of the length of each of the two words (used without proof in Bridson and Wilton, 2015, Section 8, proof of Theorem 8.2).
- Prove that from a finite presentation of a group $G$ an algorithm produces a short exact sequence $1\to N\to\Gamma\to G\to1$ in which $N$ is a $2$-generator group and $\Gamma$ is torsion-free, hyperbolic and given by a finite $C'(1/6)$ presentation (used without proof in Bridson and Wilton, 2015, Section 8, proof of Theorem 8.2, citing Rips, *Subgroups of small cancellation groups*, 1982).
- Prove that every torsion-free group given by a finite $C'(1/6)$ presentation is the fundamental group of a compact non-positively curved cube complex (used without proof in Bridson and Wilton, 2015, Section 8, proof of Theorem 8.2, citing Wise, *Cubulating small cancellation groups*, 2004).

## Sources

- M. R. Bridson and H. Wilton, "The triviality problem for profinite completions", Inventiones Mathematicae 202 (2015), no. 2, 839–874, https://doi.org/10.1007/s00222-015-0578-8, Section 8, Theorem 8.2; read as arXiv:1401.2273v3.

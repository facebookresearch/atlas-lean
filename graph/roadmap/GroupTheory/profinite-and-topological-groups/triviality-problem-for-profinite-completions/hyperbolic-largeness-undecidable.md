# Largeness and virtual first Betti number of torsion-free hyperbolic groups are undecidable

No algorithm decides, from a finite presentation of a torsion-free hyperbolic group, whether the group is large, or whether its virtual first Betti number is at least $d$, for any fixed $1 \le d \le \infty$.

For a group $\Gamma$ let $b_1(\Gamma) = \dim_{\mathbb{Q}} H_1(\Gamma; \mathbb{Q})$ and let the virtual first Betti number $vb_1(\Gamma) \in \{0, 1, 2, \dots\} \cup \{\infty\}$ be the supremum of $b_1(K)$ over the subgroups $K$ of finite index in $\Gamma$. There is a recursive sequence of finite presentations of torsion-free hyperbolic groups $\Gamma_n$ such that (Theorem 9.2 of the source)

1. for each $n$: $vb_1(\Gamma_n) > 0$ if and only if $vb_1(\Gamma_n) = \infty$, if and only if $\Gamma_n$ is large;
2. the set $\{ n \in \mathbb{N} : \Gamma_n \text{ is large} \}$ is recursively enumerable but not recursive.

Consequently, for every $1 \le d \le \infty$ there is no algorithm that determines whether a given torsion-free hyperbolic group $\Gamma$ has $vb_1(\Gamma) \ge d$, and no algorithm that determines whether it is large. By contrast, by Makanin's work on equations in free groups, it is decidable whether a finitely presented group maps onto a non-abelian free group.

## Depends on

- [Word-hyperbolic groups](../../../Geometry/geometric-group-theory/hyperbolic-groups/is-hyperbolic.md)
- [Large group](large-group.md)
- [First Betti number of a group](../../free-groups/automorphisms-of-free-groups/finite-index-subgroups-of-automorphism-groups-of/first-betti-rank.md)
- [Group](../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Having a proper finite-index subgroup is undecidable for finitely presented groups](proper-finite-index-subgroup-undecidable.md)
- [Largeness is undecidable for fundamental groups of finite non-positively curved square complexes](square-complex-largeness-undecidable.md)
- [Groups with property (T) have compact abelianization](../../../Geometry/geometric-group-theory/kazhdan-property-t/property-t-groups-have-compact-abelianization.md)
- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)

## Expansion

- Prove that the fundamental group of a connected finite non-positively curved square complex is torsion-free (stated without proof in Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 9, proof of Theorem 9.2).
- Prove that there is an algorithm that takes a [finite presentation](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) of a non-elementary hyperbolic group $H$ and a finite presentation of a group $G$ and outputs a presentation of a hyperbolic group $\Gamma$ in a short exact sequence $1\to N\to\Gamma\to G\to1$ with $N$ isomorphic to a quotient of $H$ (used without proof in Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 9, Theorem 9.1, citing Belegradek and Osin, *Rips construction and Kazhdan property (T)*, 2008).
- Prove that when $H$ and $G$ are torsion-free, the group $\Gamma$ produced by that algorithm can be taken torsion-free (used without proof in Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 9, Theorem 9.1, citing Belegradek and Osin, *Rips construction and Kazhdan property (T)*, 2008).
- Define a discrete group $\Gamma$ to have Kazhdan's Property (T) when every unitary representation of $\Gamma$ on a Hilbert space that has almost invariant vectors, that is, for every finite $S\subseteq\Gamma$ and $\varepsilon>0$ a unit vector $\xi$ with $\|s\xi-\xi\|<\varepsilon$ for all $s\in S$, has a nonzero invariant vector (used without proof in Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 9, proof of Theorem 9.2).
- Prove that there is a torsion-free non-elementary hyperbolic group with Property (T), for example a torsion-free uniform lattice in $\mathrm{Sp}(n,1)$ (stated without proof in Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 9, proof of Theorem 9.2).
- Prove that every quotient of a group with Property (T) has Property (T) (stated without proof in Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 9, proof of Theorem 9.2).
- Prove that every subgroup of finite index in a group with Property (T) has Property (T) (stated without proof in Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 9, proof of Theorem 9.2).
- Prove that a group that maps onto a [large](large-group.md) group is large (used without proof in Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 9, proof of Theorem 9.2).
- Prove that a large group has infinite virtual first Betti number (stated without proof in Bridson and Wilton, 2015, arXiv:1401.2273v3, Introduction).
- Prove that a group with positive virtual first Betti number has a proper subgroup of finite index (used without proof in Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 9, proof of Theorem 9.2).
- Prove that a connected finite complex has a proper connected finite-sheeted covering if and only if its fundamental group has a proper subgroup of finite index (stated without proof in Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 7).

## Sources

- M. R. Bridson and H. Wilton, "The triviality problem for profinite completions", Inventiones Mathematicae 202 (2015), no. 2, 839–874, https://doi.org/10.1007/s00222-015-0578-8; arXiv:1401.2273v3 (Theorem D, Corollary 7.8, Theorem 9.1 and Theorem 9.2 of arXiv:1401.2273v3).

# The isomorphism problem for finitely presented subgroups of braid groups is unsolvable

For every sufficiently large $n$, no algorithm decides whether two finitely presented subgroups of the braid group $B_n$ are isomorphic.

For $n \ge 1$ let $\mathfrak{C}_n$ be the class of finitely presented subgroups of the braid group $B_n$ on $n$ strands. If $n$ is sufficiently large, the isomorphism problem for $\mathfrak{C}_n$ is unsolvable: there is no algorithm that, on input of two members $A, B$ of $\mathfrak{C}_n$, halts and determines whether $A \cong B$ (Corollary 6 of the source).

## Depends on

- [Braid group on n strands](../endomorphisms-of-braid-groups/braid-group.md)
- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [Every right-angled Artin group is a quasi-isometrically embedded subgroup of a pure braid group](right-angled-artin-groups-embed-in-pure-braid-groups.md)

## Proof depends on

- [The isomorphism problem for finitely presented subgroups of some right-angled Artin group is unsolvable](../subgroups-of-right-angled-artin-groups/raag-subgroups-isomorphism-problem-unsolvable.md)

## Proof sketch

Bridson's result gives a fixed right-angled Artin group whose finitely presented subgroups have an unsolvable isomorphism problem. Embed that group in a pure braid group, and hence in $B_n$ for all sufficiently large $n$ by adding trivial strands. This sends finitely presented subgroups to isomorphic copies. A decision procedure for the braid subgroups would therefore solve the problem for the original subgroups; if the input includes subgroup generators in the ambient group, rewrite them using the fixed images of its generators.

## Sources

- S. Kim and T. Koberda, "Anti-trees and right-angled Artin subgroups of braid groups", Geometry & Topology 19 (2015), no. 6, 3289–3306, https://doi.org/10.2140/gt.2015.19.3289; [arXiv:1312.6465v4](https://arxiv.org/abs/1312.6465v4) (Corollary 6, Theorem 18 and the proofs of Corollaries 6 and 7 in Section 5.6, of arXiv:1312.6465v4).

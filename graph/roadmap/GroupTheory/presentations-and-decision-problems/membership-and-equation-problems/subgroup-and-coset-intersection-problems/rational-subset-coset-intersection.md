# Effective intersection of a rational subset with a finite-index coset

Let $G$ be a group, $H\le G$ a subgroup with finitely many right cosets, and $g\in G$. Suppose $R\subseteq G$ is represented by a finite directed automaton whose edge labels lie in a finite set $S\subseteq G$: $R$ consists of the ordered products of labels along paths from the initial state to an accepting state, with the empty product equal to the identity. Then $R\cap Hg$ is rational in $G$, meaning that it too is represented by such an automaton. An automaton for the intersection can be computed from the automaton for $R$ and the finite graph with vertices the right cosets of $H$ and an edge labeled $s$ from $Hx$ to $Hxs$ for each coset $Hx$ and each $s\in S$. In the coset graph, $H$ is marked as the initial vertex and $Hg$ as the target vertex; both marks can be on the same vertex if $g\in H$. The labels are indexed consistently in both inputs.

## Depends on

- [Group](../../../group-basics/group.md)
- [Rational subset membership problem](../submonoid-and-rational-subset-membership/rational-subset-membership-problem.md)

## Proof depends on

None.

## Sources

- Corentin Bodart, "Membership problems in nilpotent groups", Journal of Groups, Complexity, Cryptology 17 (2025), no. 1, article 13954, doi:10.46298/jgcc.2025.17.1.13954, arXiv:2401.15504v6, Section 1.2, Lemma 1.2(a–b), p. 2:7.

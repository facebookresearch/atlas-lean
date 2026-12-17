# Some Brin–Thompson group has unsolvable isomorphism problem for finitely presented subgroups

There exists $n \ge 1$ such that the isomorphism problem for finitely presented subgroups of the Brin–Thompson group $nV$ is unsolvable, and $nV$ has a subgroup with unsolvable subgroup membership and conjugacy problems.

There exists an $n \ge 1$ with the following properties (Corollary 1.6 of the source):

1. the isomorphism problem for finitely presented subgroups of $nV$ is unsolvable;
2. there is a subgroup $H \le nV$ with unsolvable subgroup membership problem and unsolvable conjugacy problem.

The source does not settle these problems for Thompson's group $V$ itself and notes that $n = 1$ is conceivable.

## Depends on

- [Brin–Thompson groups](brin-thompson-group.md)
- [Group](../../../../GroupTheory/group-basics/group.md)
- [Membership problem for a subset of a finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/membership-and-equation-problems/submonoid-and-rational-subset-membership/membership-problem-for-a-subset.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Isomorphism of finitely presented subgroups of right-angled Artin groups is unsolvable](../../../../GroupTheory/presentations-and-decision-problems/braid-and-artin/subgroups-of-right-angled-artin-groups/raag-subgroups-isomorphism-problem-unsolvable.md)
- [A right-angled Artin group with a subgroup of unsolvable conjugacy and membership problems](../../../../GroupTheory/presentations-and-decision-problems/braid-and-artin/subgroups-of-right-angled-artin-groups/raag-subgroup-unsolvable-conjugacy-membership.md)

## Expansion

The source proves that every finitely generated right-angled Artin group, the group of a finite graph, embeds in $nV$ for some $n$ (indeed every virtually special group does). Bridson's undecidability results for right-angled Artin groups, an unsolvable isomorphism problem for finitely presented subgroups and a subgroup with unsolvable conjugacy and membership problems, then transfer to $nV$. The embedding theorem is the source's main result; a good expansion links a page for it.

- Prove that for every finite simple graph $\Gamma$ with $k$ vertices and $\ell$ pairs of distinct vertices not joined by an edge, the right-angled Artin group $A_\Gamma$ embeds in $nV$ for $n=k+\ell$ (Belk, Bleak and Matucci, 2016, arXiv:1602.08635v1, Theorem 1.1, p. 1, and its proof in Section 4, pp. 5–6; published as Math. Proc. Cambridge Philos. Soc. 169 (2020)).
- Prove that there is a right-angled Artin group $A$ such that no algorithm decides whether two finitely presented subgroups of $A$, each given by a finite generating set and a finite presentation, are isomorphic ([Isomorphism of finitely presented subgroups of right-angled Artin groups is unsolvable](../../../../GroupTheory/presentations-and-decision-problems/braid-and-artin/subgroups-of-right-angled-artin-groups/raag-subgroups-isomorphism-problem-unsolvable.md)).
- Prove that there are a right-angled Artin group $A$ and a finitely presented subgroup $H$ of $A$ such that the conjugacy problem of $H$ and the membership problem of $H$ in $A$ are both unsolvable ([A right-angled Artin group with a subgroup of unsolvable conjugacy and membership problems](../../../../GroupTheory/presentations-and-decision-problems/braid-and-artin/subgroups-of-right-angled-artin-groups/raag-subgroup-unsolvable-conjugacy-membership.md)).
- Prove that if a finitely generated group $A$ embeds in a finitely generated group $G$ and the isomorphism problem for finitely presented subgroups of $A$ is unsolvable, then the isomorphism problem for finitely presented subgroups of $G$ is unsolvable (used without proof in Belk, Bleak and Matucci, 2016, arXiv:1602.08635v1, Section 1, p. 3; published as Math. Proc. Cambridge Philos. Soc. 169 (2020)).
- Prove that if a finitely generated group $A$ embeds in a finitely generated group $G$ and a subgroup $H\le A$ has unsolvable membership problem in $A$, then the image of $H$ in $G$ has unsolvable membership problem in $G$ (used without proof in Belk, Bleak and Matucci, 2016, arXiv:1602.08635v1, Section 1, p. 3; published as Math. Proc. Cambridge Philos. Soc. 169 (2020)).
- Prove that if a finitely generated group $A$ embeds in a group $G$ and a finitely generated subgroup $H\le A$ has unsolvable conjugacy problem, then the image of $H$ in $G$, a group isomorphic to $H$, has unsolvable conjugacy problem, since solvability of the conjugacy problem of a finitely generated group does not depend on the finite generating set (used without proof in Belk, Bleak and Matucci, 2016, arXiv:1602.08635v1, Section 1, p. 3; published as Math. Proc. Cambridge Philos. Soc. 169 (2020)).

## Sources

- J. Belk, C. Bleak and F. Matucci, "Embedding right-angled Artin groups into Brin–Thompson groups", Mathematical Proceedings of the Cambridge Philosophical Society 169 (2020), no. 2, 225–229, https://doi.org/10.1017/S0305004119000112; read in arXiv:1602.08635v1, whose numbering is used here (Corollary 1.6 of arXiv:1602.08635v1).

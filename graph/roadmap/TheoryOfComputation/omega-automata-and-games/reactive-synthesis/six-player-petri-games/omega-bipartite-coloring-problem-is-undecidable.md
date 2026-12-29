# Undecidability of the ω bipartite coloring problem

No [decision procedure](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) exists for the [$\omega$ bipartite coloring problem](omega-bipartite-coloring-problem.md): no algorithm decides, given finitely many colors $C$ and a coloring constraint $(C_i, DP, HP, VP)$, whether some map from pairs of positive integers to $C$ has its initial color in $C_i$ and no diagonal, horizontal or vertical pattern in $DP$, $HP$ or $VP$ respectively.

## Expansion

The main result is derived here; its proof is in the description of the change that added this page. A good expansion adds a page for the mapping reduction from quadrant tiling to the $\omega$ bipartite coloring problem.

## Remarks

The source's claims beyond the statement above. Hannibal states this result without a proof, calling the problem a variant of the tiling problem and saying that the infinite Post correspondence problem reduces to it (§4, pp. 125–126). For colorings of finite grids, whose constraints also restrict the final color, Gimbert proves undecidability by reducing the Post correspondence problem to it effectively (Theorem 2.4 and its proof, §2, pp. 30:8–30:13), and he remarks that working with infinite solutions of the Post correspondence problem adapts his construction to deadlock-freeness winning conditions (Conclusion, p. 30:20).

## Depends on

- [The ω bipartite coloring problem](omega-bipartite-coloring-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quadrant tiling is undecidable](../../../undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- The main result is derived here; the problem and its conventions follow P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, read as arXiv:2310.01000v1, the proceedings version, which states the result without a proof: the opening of §4 and the paragraph after Definition 4.1 (pp. 125–126). <https://arxiv.org/abs/2310.01000v1>
- For the finite version in the Remarks: H. Gimbert, *Distributed asynchronous games with causal memory are undecidable*, Logical Methods in Computer Science 18(3), 2022, article 30, doi:10.46298/lmcs-18(3:30)2022, read as arXiv:2110.14768v6, the journal version: Definitions 2.1 to 2.3 and Theorem 2.4 with its proof (§2, pp. 30:8–30:13); the remark on deadlock-freeness in the Conclusion (p. 30:20). <https://arxiv.org/abs/2110.14768v6>

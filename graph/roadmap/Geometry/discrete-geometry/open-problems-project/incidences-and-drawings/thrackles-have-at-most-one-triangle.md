# A thrackle has at most one triangle

A finite simple graph with a topological thrackle drawing contains at most one triangle, counted as a cycle subgraph rather than as a traversal with a chosen start and direction.

## Depends on

- [Topological thrackle drawing](topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md): triangles are cycle subgraphs of length three.

## Proof depends on

The published proceedings state Lemma 1. The proof appears in §5 of the authors' unrefereed version.

## Expansion

Record the prerequisites used in that proof: the exclusion of $4$-cycles and of two vertex-disjoint odd cycles (Lovász–Pach–Szegedy, Lemma 2.1(i)–(ii)), and the crossing criterion at the only common vertex of two cycles in a thrackle drawing (Lemma 2.2). Separate the remaining plane crossing-order argument for two triangles that share exactly one vertex (Fulek–Pach, §5, Figure 3).

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §1, p. 160, and §3, Lemma 1, p. 162.
- Fulek and Pach, [authors' unrefereed version, arXiv:1708.08037v1](https://arxiv.org/pdf/1708.08037v1), §5, “Omitted proofs,” proof of Lemma 1 and Figure 3, p. 8.
- L. Lovász, J. Pach, and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), 369–376, §2, Lemmas 2.1–2.2, pp. 371–372.

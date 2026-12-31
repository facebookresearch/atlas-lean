# A thrackle has at most one triangle

A finite simple graph with a topological thrackle drawing in the plane contains at most one triangle. A triangle is counted as a cycle subgraph of length three, not as a traversal with a chosen start and direction.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md).

## Proof depends on

- [No two vertex-disjoint odd cycles](thrackles-have-no-disjoint-odd-cycles.md): the proof uses Lemma 2.1(ii) to exclude disjoint triangles.
- [No four-cycle](../thrackles-have-no-four-cycle.md): the proof excludes triangles sharing an edge by the four-cycle in their union.
- [Crossing at the unique common vertex](thrackled-cycles-cross-at-common-vertex.md): the proof uses Lemma 2.2 for the two odd cycles in the remaining case.
- [Jordan curve separation](../../../../../Topology/not-yet-classified/jordan-curve-separation.md): the omitted argument uses the interior and exterior of the curve formed by a drawn triangle.

## Expansion

The published proceedings state Lemma 1 but omit its proof. For each application of Lovász–Pach–Szegedy's lemmas, justify the no-three-edges convention: restrict the drawing to the union of the two triangles and check that the restricted drawing still satisfies the one-meeting rule and has no three pairwise nonincident edges. This check is needed in the disjoint, shared-edge, and unique-common-vertex cases.

For the remaining case, two triangles $vzy$ and $vwu$ share exactly the vertex $v$. Give a sourced or checked account of the placement of $u$ and $w$ relative to the Jordan curve of $vzy$, the order of the crossings of $wu$ with $vy$, $yz$, and $zv$ (up to reversal), and the corresponding order along $zy$. Explain why the two orders, with the required single meetings of every edge pair, cannot occur together. The authors' unrefereed §5, Figure 3, is a guide to this step, not a settling source for a separate crossing-order lemma.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §1, p. 160, §2, p. 161 (cycle convention), and §3, Lemma 1, p. 162.
- Fulek and Pach, [authors' unrefereed version, arXiv:1708.08037v1](https://arxiv.org/abs/1708.08037v1), §5, “Omitted proofs,” proof of Lemma 1 and Figure 3, p. 8.
- L. Lovász, J. Pach, and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), 369–376, §2, Lemmas 2.1–2.2, pp. 371–372.
- R. Fulek and J. Pach, [*A computational approach to Conway's thrackle conjecture*](https://doi.org/10.1007/978-3-642-18469-7_21), authors' copy of the proceedings paper, §1, p. 1 of the PDF (restriction to subgraphs).

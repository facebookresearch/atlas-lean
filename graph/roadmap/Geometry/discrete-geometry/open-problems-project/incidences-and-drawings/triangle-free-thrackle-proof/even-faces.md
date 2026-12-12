# Faces of a parity embedding have even size

In a parity embedding of a finite simple connected graph in the real projective plane, every face has even size.

A [parity embedding](../projective-plane-parity-embedding.md) has no crossings
and sends each cycle of odd length to a one-sided simple closed curve and
each cycle of even length to a two-sided one. In the real projective plane,
removing a one-sided curve leaves the plane connected; removing a two-sided
one does not. A [face](../face-size-in-a-graph-embedding.md) is a component of
the complement of the embedded graph. Its size is the length of the walk
along its boundary, counting repeated edge traversals separately. In
particular the boundary walk is not assumed to be a cycle. The assertion also
covers noncellular embeddings: if some face is not an open disk, the graph is
bipartite (its vertices split into two sets with every edge joining the sets),
and every closed walk has even length.

## Depends on

- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md)
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md)

## Proof depends on

- [Facial walks traverse an even number of twisted edges](facial-walk-twist-parity.md), in the cellular case.
- [Length parity of closed walks in a parity embedding](parity-embedding-closed-walk-twists.md), in the cellular case.
- [Bipartite graphs are the graphs without odd cycles](../../../../../GraphTheory/social-networks/balance-of-signed-graphs/is-bipartite-iff-forall-is-cycle-even.md), in the noncellular case.
- [Closed walks in a graph whose cycles are even](../../../../../GraphTheory/social-networks/balance-of-signed-graphs/even-count-p-of-forall-is-cycle.md), with every edge marked in the noncellular case.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §2, p. 161 ([authors' version](https://arxiv.org/pdf/1708.08037v1#page=2)), for face size and the last sentence of the section: “In particular, in a parity embedding every face is of even size.” The even-face assertion is used in §3, proof of Lemma 2, p. 162.
- B. Mohar, N. Robertson, and R. P. Vitray, [“Planar graphs on the projective plane”](https://www.sfu.ca/~mohar/Reprints/1996/BM96_DM149_Robertson_PlanarGraphs.pdf#page=3), *Discrete Mathematics* 149 (1996), 141–157, pp. 142–144, for representativity (the fewest intersections of a noncontractible simple closed curve with the graph), deletion inside a disk disjoint from the graph on its boundary (a 0-reduction), and the criterion “a non-spherical embedding $\psi$ is cellular if and only if it is 0-reduced and $\rho(\psi)\geq 1$” just before Proposition 2.2.
- S. Cabello, M. DeVos, J. Erickson, and B. Mohar, [“Finding one tight cycle”](https://jeffe.cs.illinois.edu/pubs/pdf/tight.pdf#page=9), *ACM Transactions on Algorithms* 6, no. 4 (2010), §4, after Lemma 4.2: “any two non-contractible cycles in the projective plane cross an odd number of times.”
- D. G. Simon, [*Conway’s thrackle conjecture: a new upper bound of $4n/3$*](https://arxiv.org/pdf/2610.31589v2#page=3), arXiv:2610.31589v2 (preprint), p. 3, paragraph before Equation (1), for the disk-face construction in a connected parity embedding containing an odd cycle; proof of Lemma 5 for the two walk-length arguments.

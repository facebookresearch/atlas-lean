# Faces of a parity embedding have even size

In a parity embedding of a finite simple connected graph in the real projective plane, every face has even size.

A [parity embedding](../projective-plane-parity-embedding.md) has no crossings
and sends each cycle of odd length to a one-sided simple closed curve and
each cycle of even length to a two-sided one. In the real projective plane,
removing a one-sided curve leaves the plane connected; removing a two-sided
one does not. A [face](../face-size-in-a-graph-embedding.md) is a component of
the complement of the embedded graph. Its size is the length of the walk
along its boundary, counting repeated edge traversals separately. In
particular the boundary walk is not assumed to be a cycle.

## Expansion

- Find a settling source or a checked Lean proof that a connected graph with a
  parity embedding in the real projective plane and an odd cycle has only
  faces homeomorphic to open disks. By contraposition, this would rule out
  odd cycles in the noncellular case, so the closed-walk lemma below would
  apply with every edge marked.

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

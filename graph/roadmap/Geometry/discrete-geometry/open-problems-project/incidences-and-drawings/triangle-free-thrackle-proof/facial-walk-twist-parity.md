# Facial walks traverse an even number of twisted edges

Let a finite simple connected graph have a cellular
[embedding in the real projective plane](../graph-embeddings-in-the-two-planes.md).
An embedding is cellular if every [face](../face-size-in-a-graph-embedding.md)
is homeomorphic to an open disk. Choose a
[rotation scheme](../facial-corners-in-a-rotation-scheme.md): local orientations
of small vertex disks, the corresponding cyclic orders of edge ends, and a
twist bit for each edge. An edge is *twisted* if carrying the orientation from
one endpoint along the edge disagrees with the chosen orientation at the other
endpoint. This condition is the same in either direction of traversal.

Every facial walk (the closed walk along the boundary of a face) is two-sided
in the orientation sense: transporting a local surface orientation once around
it returns the same orientation. It therefore traverses an even number of
twisted edges, counting each traversal separately, including repeated uses of
the same edge.

## Depends on

- [Graph embeddings in the plane and projective plane](../graph-embeddings-in-the-two-planes.md)
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md)
- [Facial corners in a rotation scheme](../facial-corners-in-a-rotation-scheme.md)

## Proof depends on

None.

## Sources

- D. Archdeacon, [“Topological graph theory: a survey”](https://www.math.u-szeged.hu/~hajnal/courses/PhD_Specialis/Archdeacon.pdf#page=8), *Congressus Numerantium* 115 (1996), 5–54, §2.5, p. 8 of the linked copy, paragraph beginning “Conversely, we can take a signed rotation.” For facial walks, the tracing rule says: “We continue this way until we return to the same edge-end in the same state.” The states are the two senses of the local orientation, and a negative edge toggles the state.
- D. G. Simon, [*Conway’s thrackle conjecture: a new upper bound of $4n/3$*](https://arxiv.org/pdf/2610.31589v2#page=3), arXiv:2610.31589v2 (preprint), p. 3, proof of Lemma 5: “A facial walk is the boundary walk of a disk face and hence is null-homotopic, even when it repeats vertices or edges. It therefore preserves local orientation.”
- M. N. Ellingham, “Construction Techniques for Graph Embeddings,” *2014 PhD Summer School in Discrete Mathematics*, University of Primorska Press, Famnit Lectures 3 (2014), §1, [printed p. 5 (viewer p. 17)](https://www.hippocampus.si/ISBN/978-961-6832-93-9/files/basic-html/page17.html), for cellular embeddings; [printed p. 6 (viewer p. 18)](https://www.hippocampus.si/ISBN/978-961-6832-93-9/files/basic-html/page18.html), “Rotation schemes”: “A walk is 1-sided if and only if it contains an odd number of twisted (type 1) edges.”

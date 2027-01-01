# A thrackle has no two vertex-disjoint odd cycles

Let $G$ be a finite simple graph that admits a thrackle drawing in the plane in the convention of Lovász, Pach, and Szegedy. Vertices are distinct points, and each edge is a Jordan arc joining its endpoints and passing through no other vertex. Incident edges meet only at their common endpoint, nonincident edges meet exactly once in a proper crossing, and no three edges have a common interior crossing. Then $G$ contains no two vertex-disjoint cycles both of odd length.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md), with the additional convention excluding common interior crossings of three edges.
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md).

## Proof depends on

- [Two-coloring the faces of an even-degree plane graph](even-degree-plane-graph-face-coloring.md): background for the even parity of proper crossings of two closed plane curves. The curves of the cycles can have self-crossings.

## Proof outline

The proof of Lemma 2.1(ii) notes that two vertex-disjoint odd cycles would be drawn as two closed curves crossing each other properly an odd number of times, contradicting even crossing parity in the plane.

## Sources

- L. Lovász, J. Pach, and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), 369–376, §1, pp. 369–370 (drawing convention), and §2, Lemma 2.1(ii) and its proof, p. 371.

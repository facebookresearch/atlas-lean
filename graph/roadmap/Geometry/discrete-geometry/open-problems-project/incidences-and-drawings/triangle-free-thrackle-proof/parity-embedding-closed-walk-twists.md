# Length parity of closed walks in a parity embedding

Let $G$ be a finite simple connected graph with a cellular
[parity embedding](../projective-plane-parity-embedding.md) in the real
projective plane. Cellularity means that each
[face](../face-size-in-a-graph-embedding.md) is homeomorphic to an open disk.
A parity embedding has no crossings; the complement of an odd cycle is
connected and the complement of an even cycle is disconnected. Here a [cycle](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md)
is a closed walk of length at least three with no repeated vertex apart from
its initial and final vertex. Its image is a simple closed curve. In the real
projective plane a simple closed curve has connected complement exactly when
transporting a local surface orientation once around it reverses that
orientation.

Choose local orientations at the vertices as in a
[rotation scheme](../facial-corners-in-a-rotation-scheme.md). An edge is
*twisted* if transporting the local orientation along it makes it disagree
with the orientation chosen at the other end.

A closed walk is a sequence $v_0,\ldots,v_m$ of vertices with consecutive
vertices adjacent and $v_m=v_0$. For any such walk, including $m=0$, the
number of traversals of twisted edges is congruent to $m$ modulo two. Both
counts include repetitions of edges; the walk need not be a cycle.

## Depends on

- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md)
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md)
- [Facial corners in a rotation scheme](../facial-corners-in-a-rotation-scheme.md)
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md)

## Proof depends on

- [Closed walks in a graph whose cycles are even](../../../../../GraphTheory/social-networks/balance-of-signed-graphs/even-count-p-of-forall-is-cycle.md), applied with the sign marking untwisted edges.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §2, p. 161 ([authors' version](https://arxiv.org/pdf/1708.08037v1#page=2)), for parity embeddings defined by whether a cycle separates.
- D. Bulavka, É. Colin de Verdière, and N. Fuladi, [*Computing Shortest Closed Curves on Non-Orientable Surfaces*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol293-socg2024/LIPIcs.SoCG.2024.28/LIPIcs.SoCG.2024.28.pdf#page=7), SoCG 2024, §2.1 for sidedness of a simple closed curve and §2.4, Lemma 2.3(1), (3), p. 28:7, for the sidedness and separation criteria. The real projective plane has Euler genus one, so the signature in that lemma has just one bit: one-sidedness tests whether it is 1, and separation tests whether it is 0.
- S. Schluchter, [“Cosets, voltages, and derived embeddings”](https://ajc.maths.uq.edu.au/download/67/ajc_v67_p438.pdf#page=4), *Australasian Journal of Combinatorics* 67 (2017), 438–462, §2.1, pp. 441–442, for the equivalence between Möbius-band neighborhoods and orientation reversal on a cycle.
- M. N. Ellingham, “Construction Techniques for Graph Embeddings,” *2014 PhD Summer School in Discrete Mathematics*, University of Primorska Press, Famnit Lectures 3 (2014), [printed p. 5 (viewer p. 17)](https://www.hippocampus.si/ISBN/978-961-6832-93-9/files/basic-html/page17.html) for cellularity and [printed p. 6 (viewer p. 18)](https://www.hippocampus.si/ISBN/978-961-6832-93-9/files/basic-html/page18.html), “Rotation schemes,” for the criterion that a closed walk is one-sided exactly when its twist count is odd.
- F. Harary, [“On the notion of balance of a signed graph”](https://doi.org/10.1307/mmj/1028989917), *Michigan Mathematical Journal* 2 (1953), 143–146, for passing from cycles to closed walks in a balanced signing.

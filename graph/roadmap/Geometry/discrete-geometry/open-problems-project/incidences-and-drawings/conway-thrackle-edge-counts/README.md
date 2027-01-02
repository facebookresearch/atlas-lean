# Conway’s thrackle question: straight edges and topological reductions

The [extremal edge count](extremal-edge-count-for-thrackles.md) uses the smooth-arc convention and allows curved edges. [Conway’s upper-bound conjecture](conways-thrackle-edge-bound-conjecture.md) asks whether that count is at most the number of vertices. Separate the [straight-line case](straight-line-thrackle-sparsity.md), where the proposed inequality holds, from the [reduction to two even cycles meeting at one vertex](thrackle-reduction-to-even-cycle-pairs.md), which concerns the topological conjecture. The [Fulek–Pach edge bound](../fulek-pach-thrackle-edge-bound.md) applies to topological thrackles but does not give coefficient one.

- [The extremal edge count for thrackles](extremal-edge-count-for-thrackles.md)
- [Conway’s upper-bound conjecture for thrackles](conways-thrackle-edge-bound-conjecture.md)
- [Cycles of length at least five admit topological thrackles](cycles-of-length-at-least-five-admit-thrackles.md)
- [The straight-line edge bound](straight-line-thrackle-sparsity.md)
- [Interior intersections near a proper crossing](proper-segment-crossing-persists.md)
- [Leftmost edge at a pointed vertex](leftmost-incident-edge.md)
- [Leftmost choices cover the edges in general position](leftmost-edges-cover-thrackle.md)
- [The reduction for drawings by arcs](thrackle-reduction-to-even-cycle-pairs.md)
- [Branch degrees in a leafless bicyclic graph](branch-degrees-in-a-leafless-bicyclic-graph.md)
- [Maximal bare paths and returning cycles](maximal-bare-paths-and-returning-cycles.md)
- [Decomposition into maximal bare paths](decomposition-into-maximal-bare-paths.md)
- [Cycle and path forms of a leafless bicyclic graph](cycle-and-path-forms-of-a-leafless-bicyclic-graph.md)
- [Conway's odd-cycle doubling gives a bipartite graph](conway-odd-cycle-doubling.md)

## The straight-line count

For vertices in general position, Perles’s proof selects at most one incident edge per vertex. The geometric step is that every edge is selected at an endpoint; the count then compares the number of selected edges with the number of vertices. The argument for the selection uses straight segments, not general arcs.

## Drawing conventions

The Open Problems Project uses [smooth arcs with distinct tangents at a meeting](../the-one-meeting-rule-for-thrackle-drawings.md). Lovász–Pach–Szegedy and Fulek–Pach (not read; unverified) use [topological thrackles](../topological-thrackle-drawing.md): incident edges meet only at the endpoint and nonincident edges meet once in a proper crossing. The reduction below is stated in the latter convention. An [odd number of meetings](../generalized-plane-thrackle-drawing.md) in place of exactly one gives a different problem. Lovász–Pach–Szegedy, Theorem 1.4 and its consequence in §1, show why the conjectured edge inequality does not extend to that relaxation: bipartite planar graphs admit such drawings and can have $2n-4$ edges.

## From excess edges to a specific drawing obstruction

The last paragraphs of Fulek–Pach §2 (not read; unverified) give Woodall’s reduction. A counterexample has a connected component with more edges than vertices. A spanning tree and two extra edges give a connected subgraph with one more edge than vertex; deleting degree-one vertices preserves this excess. Among the vertices left, the sum of the degrees minus two per vertex is two. The resulting graph consists of two cycles joined by a path, two cycles with only a common vertex, or the union of three internally disjoint paths between two vertices (two cycles sharing a path).

This abstract graph reduction is not yet the drawing reduction. For a nonzero connecting or shared path, Figure 4 of Fulek–Pach §2 (not read; unverified) describes how to double the path in the drawing and obtain two cycles with just a common vertex. If either cycle is odd, apply Conway’s cycle doubling (Lemma 5) and use the path step again if necessary, as in the same section. The resulting obstruction has two even cycles and a single common vertex. It still needs to be excluded: if the lengths are $a$ and $b$, it has $a+b$ edges on $a+b-1$ vertices.

The straight-line case cannot exclude this configuration for arcs. Conversely, a topological example with equally many edges and vertices does not rule out an excess. For examples attaining equality in the topological convention, Fulek–Pach §1 (not read; unverified) gives drawings of the five- and six-cycles in Figure 1 and cites Woodall for cycles of every length at least five.

## Sources

- [The Open Problems Project, problem 30](https://topp.openproblem.net/p30), statement and drawing convention.
- L. Lovász, J. Pach, and M. Szegedy, [*On Conway’s Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), 369–376, §1 and Theorem 1.4; author copy, §1.
- R. Fulek and J. Pach, [*A computational approach to Conway’s thrackle conjecture*](https://doi.org/10.1016/j.comgeo.2011.02.001), *Computational Geometry* 44 (2011), 345–355, §§1–2; [proceedings edition](https://doi.org/10.1007/978-3-642-18469-7_21), author copy, §2, Lemma 5 and Figure 4 (not read; unverified).

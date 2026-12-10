# The thrackle conjecture is equivalent to excluding two even cycles with one common vertex

A thrackle in the plane is a drawing of a finite simple graph by distinct vertex points and simple edge arcs between their endpoints, with no arc passing through a third vertex. Incident edges meet only at their common endpoint; nonincident edges meet exactly once, in a proper crossing.

The assertion that every such thrackle has at most as many edges as vertices is equivalent to the assertion that no graph consisting of two even cycles with exactly one common vertex admits such a drawing. The obstruction in the second assertion contains only the vertices and edges of the two cycles. It is the graph of a new drawing in the reduction, not necessarily a subgraph of the original counterexample.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md).

## Proof depends on

- [The three shapes of a leafless bicyclic graph](leafless-bicyclic-graph-shapes.md).
- [Conway's doubling of an odd cycle in a thrackle](conway-odd-cycle-doubling.md).
- [Bipartite graphs are the graphs without odd cycles](../../../../../GraphTheory/social-networks/balance-of-signed-graphs/is-bipartite-iff-forall-is-cycle-even.md).

## Expansion

The [roadmap](README.md) separates the abstract graph reduction from the drawing operations. Record restriction of the drawing to a subgraph and the choice of a connected counterexample with one more edge than vertex and no leaves. In the reverse implication the cycles of lengths $a$ and $b$ have $a+b$ edges on $a+b-1$ vertices.

Fulek recalls Woodall's path doubling in Figure 4, which splits $u$ and the internal vertices of $uv$ but leaves $v$ unsplit. Derived here, not stated by the cited sources: in the joined case, the cycle at $u$ opens into a path between the split vertices; close it with the two strands of the doubled path through $v$. The cycle at $v$ stays unchanged. In the shared-path case, the two other paths from $u$ to $v$ start at different split vertices; close each with its own strand of the doubled path. Verify the drawing in both cases, including a path of length one: check pairs of copied edges, pairs previously incident at split vertices, and pairs still incident at $v$. Every pair must meet exactly once, not just an odd number of times.

After doubling an odd cycle, account for the possible change from a common vertex to a shared path before reapplying the path step. Derived here, not stated by the cited sources: use the bipartiteness conclusion of cycle doubling to obtain even lengths before that second path step, and check that the shared-path construction preserves the two chosen cycle lengths.

## Remarks

This is the reduction for topological thrackles, not a solution of [the extremal question posed by the Open Problems Project](conways-question-on-thrackle-edge-counts.md).

## Sources

- L. Lovász, J. Pach, and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), 369–376, §1, pp. 369–370 (drawing convention, including no triple interior crossings) and p. 370, paragraph after the conjecture (reduction).
- R. Fulek, [*Intersection Patterns of Edges in Topological Graphs*](https://doi.org/10.5075/epfl-thesis-5334), EPFL thesis 5334 (2012), §2, p. 8 and §3, p. 11 (drawing, thrackle and restriction to subgraphs); §3, p. 12, Figure 2 (dumbbell types); §3.1, Lemma 3.5 and Figure 3, pp. 14–15, and the closing paragraphs and Figure 4, pp. 15–16 (Woodall's reduction).
- R. Fulek and J. Pach, [*A computational approach to Conway’s thrackle conjecture* (authors' copy associated with the GD 2010 proceedings)](https://users.renyi.hu/~pach/publications/thrackleLNCS0080910.pdf), §2, Lemma 5 and Figure 3(b), p. 4, and the closing paragraphs and Figure 4, p. 5 of that copy. Bibliographic links: [GD 2010 proceedings](https://doi.org/10.1007/978-3-642-18469-7_21) and [journal edition](https://doi.org/10.1016/j.comgeo.2011.02.001), *Computational Geometry* 44 (2011), 345–355.

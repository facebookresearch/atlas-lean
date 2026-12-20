# The topological thrackle conjecture reduces to two even cycles with one common vertex

A thrackle in the plane is a drawing of a finite simple graph by distinct vertex points and simple edge arcs between their endpoints, with no arc passing through a third vertex. Incident edges meet only at their common endpoint; nonincident edges meet exactly once, in a proper crossing.

In Woodall's reduction, as recalled by Fulek, suppose no graph consisting of two even cycles with exactly one common vertex admits a thrackle drawing in the plane. Then every thrackle in the plane has at most as many edges as vertices. The graph in the hypothesis contains only the vertices and edges of the two cycles.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md).

## Proof depends on

- [Cycle and path forms of a leafless bicyclic graph](cycle-and-path-forms-of-a-leafless-bicyclic-graph.md).
- [Conway's odd-cycle doubling gives a bipartite graph](conway-odd-cycle-doubling.md): this gives bipartiteness and the length of the doubled cycle, not a verification that the doubled drawing is a thrackle.
- [Bipartite graphs are the graphs without odd cycles](../../../../../GraphTheory/social-networks/balance-of-signed-graphs/is-bipartite-iff-forall-is-cycle-even.md).

## Expansion

The [roadmap](README.md) separates the abstract graph reduction from the drawing operations. Record restriction of the drawing to a subgraph and the choice of a connected counterexample with one more edge than vertex and no leaves. In Fulek's account of Woodall's reduction, the obstruction is obtained by constructing a new drawing, not by finding a subgraph of the original counterexample.

Fulek recalls Woodall's path doubling in Figure 4, with $u$ split and $v$ unsplit.

Derived here, not stated by the cited sources: double the internal vertices as well, so that there are two strands from the two copies of $u$ to $v$. In the joined case, the cycle at $u$ opens into a path between the split vertices; close it with the two strands through $v$. The cycle at $v$ stays unchanged. In the shared-path case, the two other paths from $u$ to $v$ start at different split vertices; close each with its own strand. Verify the drawing in both cases, including a path of length one: check pairs of copied edges, pairs previously incident at split vertices, and pairs still incident at $v$.

Fulek recalls doubling an odd cycle and repeating the path step if needed. A complete formalization needs the drawing-preservation claim for the cycle step, not just its bipartiteness conclusion. Both operations must preserve exactly one meeting per edge pair, not just odd parity.

Derived here, not stated by the cited sources: after doubling an odd cycle, account for the possible change from a common vertex to a shared path. Use bipartiteness to get even cycle lengths before the second path step, and check that the shared-path construction preserves the two chosen lengths.

## Remarks

This is the reduction for topological thrackles, not a solution of [the extremal question posed by the Open Problems Project](conways-question-on-thrackle-edge-counts.md). Lovász, Pach, and Szegedy also assume that no three edges cross at the same point (§1, p. 369); the drawing convention above follows Fulek's thesis.

## Sources

- L. Lovász, J. Pach, and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), 369–376, §1, p. 370, paragraph after the conjecture (reduction).
- R. Fulek, [*Intersection Patterns of Edges in Topological Graphs*](https://doi.org/10.5075/epfl-thesis-5334), EPFL thesis 5334 (2012), §2, p. 8 and §3, p. 11 (drawing, thrackle and restriction to subgraphs); §3, p. 12, Figure 2 (dumbbell types); §3.1, Lemma 3.5 and Figure 3, pp. 14–15. The closing paragraphs and Figure 4, pp. 15–16, recall and sketch Woodall's observation.
- R. Fulek and J. Pach, [*A computational approach to Conway’s thrackle conjecture* (authors' copy associated with the GD 2010 proceedings)](https://users.renyi.hu/~pach/publications/thrackleLNCS0080910.pdf), §2, Lemma 5 and Figure 3(b), p. 4, and the closing paragraphs and Figure 4, p. 5 of that copy. Bibliographic links: [GD 2010 proceedings](https://doi.org/10.1007/978-3-642-18469-7_21) and [journal edition](https://doi.org/10.1016/j.comgeo.2011.02.001), *Computational Geometry* 44 (2011), 345–355.

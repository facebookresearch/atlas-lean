# Rectangle-DAGs (dag-like communication protocols)

Let $X$, $Y$ and $O$ be sets of inputs of Alice, inputs of Bob and outputs, and let $S \subseteq X \times Y \times O$ be a two-party search relation. A *rectangle* is a pair $(A, B)$ of sets $A \subseteq X$ and $B \subseteq Y$; its points are the pairs of the product $A \times B$. A **rectangle-DAG** for $S$ on a finite vertex set $V$ consists of a root $v_0 \in V$, for each vertex $v$ a finite set of children, a rectangle $(A_v, B_v)$ for each vertex, with points $R_v = A_v \times B_v$, and an output $o_v \in O$ for each sink (a vertex with no children), such that:

- descent from a vertex to a child is well founded, so there are no directed cycles;
- the root is a child of no vertex;
- every vertex has at most two distinct children;
- the points of the root rectangle are all of $X \times Y$;
- every point of the rectangle of a non-sink vertex is a point of the rectangle of one of its children;
- every sink output is valid on the whole sink rectangle: $S(x, y, o_v)$ for every $(x, y) \in R_v$.

A vertex may have several parents, a vertex may have a single child, and the rectangles of the children may overlap. Totality is not a separate hypothesis on $S$.

## Related topics

- [Size of a rectangle-DAG](size-of-a-rectangle-dag.md)
- [Total](total.md)
- [Exists protocol](exists-protocol.md)
- [Rectangle-DAGs for a total two-party search problem](rectangle-dag-model.md)
- [Monotone circuits are rectangle-DAGs for monotone Karchmer–Wigderson games](monotone-circuit-rectangle-dag.md)

## Sources

- A. A. Razborov, "Unprovability of lower bounds on circuit size in certain fragments of bounded arithmetic", Izvestiya Mathematics 59 (1995) 205-227.
- D. Sokolov, "Dag-like communication and its applications", CSR (2017).
- P. Pudlák, "On extracting computations from propositional proofs", FSTTCS (2010).
- A. Garg, M. Göös, P. Kamath, D. Sokolov, "Monotone circuit lower bounds from resolution", STOC (2018); Theory of Computing 16 (2020).

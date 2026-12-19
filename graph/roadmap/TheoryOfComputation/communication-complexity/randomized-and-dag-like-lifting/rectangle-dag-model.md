# Rectangle-DAGs for a total two-party search problem

For any two-party search relation `S ⊆ X × Y × O` (totality of `S` is already implied by the existence of a `RectangleDAG` or by the seven conditions), a labelled directed graph is
represented by `RectangleDAG` exactly when it is acyclic, its root has no incoming edges,
its out-degree is at most two, every vertex label is a combinatorial rectangle, its root
label is the full input product, every non-sink rectangle is covered by its children's
rectangles, and every sink output is valid throughout its rectangle. The representation
preserves the vertices, root, edges, rectangle points, and sink outputs.

The vertex type is finite, as in the cited sources. Its size is the natural-number node count
`Fintype.card V`, counting a shared vertex once. The input and output types need not be finite.
Unary nodes are allowed, and the covering rectangles may overlap. The root condition follows the
rooted-DAG convention in Garg–Göös–Kamath–Sokolov, §§2.1–2.2.

## Sources

- A. A. Razborov, "Unprovability of lower bounds on circuit size in certain fragments of bounded arithmetic", Izvestiya Mathematics 59 (1995), 205–227; D. Sokolov, "Dag-like communication and its applications", CSR (2017); P. Pudlák, "On extracting computations from propositional proofs", FSTTCS (2010); A. Garg, M. Göös, P. Kamath and D. Sokolov, "Monotone circuit lower bounds from resolution", STOC (2018), Theory of Computing 16 (2020), §§2.1–2.2.

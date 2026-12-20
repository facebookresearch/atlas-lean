# HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS is NP-complete

The HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: an undirected path graph `G = (V, E)`, that is, the vertex intersection graph of a family of paths in an undirected tree. Question: does `G` have a Hamiltonian circuit, that is, a simple cycle through every vertex?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS belongs to NP](undirected-path-graph-hamiltonian-circui-2-2.md), and [SAT reduces to HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS](sat-dec-poly-many-one-red-undirected-pat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS decision problem](undirected-path-graph-hamiltonian-circui.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS belongs to NP](undirected-path-graph-hamiltonian-circui-2-2.md)
- [SAT reduces to HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS](sat-dec-poly-many-one-red-undirected-pat.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT.
- A. A. Bertossi and M. A. Bonuccelli, "Hamiltonian circuits in interval graph generalizations", Information Processing Letters 23 (1986), 195-200, doi:10.1016/0020-0190(86)90135-3.
- ISGCI (Information System on Graph Classes and their Inclusions), class undirected path (gc_129), problem Hamiltonian cycle: NP-complete [Bertossi and Bonuccelli 1986].

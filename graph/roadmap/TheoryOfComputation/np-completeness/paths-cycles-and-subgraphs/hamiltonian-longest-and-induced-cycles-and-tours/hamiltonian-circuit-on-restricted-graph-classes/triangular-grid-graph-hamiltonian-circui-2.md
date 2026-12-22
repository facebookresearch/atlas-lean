# HAMILTONIAN CIRCUIT IN TRIANGULAR GRID GRAPHS is NP-complete

The HAMILTONIAN CIRCUIT IN TRIANGULAR GRID GRAPHS decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a finite set `V` of vertices of the tiling of the plane with unit-side equilateral triangles; the triangular grid graph `G` on `V` is the subgraph of the tiling induced by `V`. Question: does `G` have a Hamiltonian circuit?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT IN TRIANGULAR GRID GRAPHS belongs to NP](triangular-grid-graph-hamiltonian-circui-2-2.md), and [SAT reduces to HAMILTONIAN CIRCUIT IN TRIANGULAR GRID GRAPHS](sat-dec-poly-many-one-red-triangular-gri.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The HAMILTONIAN CIRCUIT IN TRIANGULAR GRID GRAPHS decision problem](triangular-grid-graph-hamiltonian-circui.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT IN TRIANGULAR GRID GRAPHS belongs to NP](triangular-grid-graph-hamiltonian-circui-2-2.md)
- [SAT reduces to HAMILTONIAN CIRCUIT IN TRIANGULAR GRID GRAPHS](sat-dec-poly-many-one-red-triangular-gri.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT.
- E. M. Arkin, S. P. Fekete, K. Islam, H. Meijer, J. S. B. Mitchell, Y. Núñez-Rodríguez, V. Polishchuk, D. Rappaport and H. Xiao, "Not being (super)thin or solid is hard: A study of grid Hamiltonicity", Computational Geometry: Theory and Applications 42 (2009), 582-605, doi:10.1016/j.comgeo.2008.11.004, Definition 2.2 and Theorem 3.1.
- ISGCI (Information System on Graph Classes and their Inclusions), class triangular grid graph (gc_1118), problem Hamiltonian cycle: NP-complete [Arkin et al. 2009].

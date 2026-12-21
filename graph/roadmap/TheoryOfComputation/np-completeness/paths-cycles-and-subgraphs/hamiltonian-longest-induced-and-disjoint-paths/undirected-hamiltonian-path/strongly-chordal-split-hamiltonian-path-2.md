# HAMILTONIAN PATH on strongly chordal split graphs is NP-complete

The HAMILTONIAN PATH on strongly chordal split graphs decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a graph `G = (V, E)` that is both a split graph (its vertex set can be partitioned into a clique and an independent set) and strongly chordal (every cycle of length at least `4` has a chord, and every cycle of even length at least `6` has an odd chord, an edge joining two vertices of the cycle at odd distance greater than `1` along the cycle). Question: does `G` contain a Hamiltonian path, that is, a simple path through every vertex (endpoints not specified)?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN PATH on strongly chordal split graphs belongs to NP](strongly-chordal-split-hamiltonian-path-2-2.md), and [SAT reduces to HAMILTONIAN PATH on strongly chordal split graphs](sat-dec-poly-many-one-red-strongly-chord.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The HAMILTONIAN PATH on strongly chordal split graphs decision problem](strongly-chordal-split-hamiltonian-path.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN PATH on strongly chordal split graphs belongs to NP](strongly-chordal-split-hamiltonian-path-2-2.md)
- [SAT reduces to HAMILTONIAN PATH on strongly chordal split graphs](sat-dec-poly-many-one-red-strongly-chord.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. Müller, "Hamiltonian circuits in chordal bipartite graphs", Discrete Mathematics 156 (1996), 291-298, doi:10.1016/0012-365X(95)00057-4.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH.

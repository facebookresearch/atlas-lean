# Finite Cayley and Schreier graphs

Structural, metric, Hamiltonian, and spectral foundations of finite Cayley and Schreier coset graphs: vertex-transitivity, connectedness and coset components, diameter and uniform eccentricity via word distance, the Moore bound, Schreier quotient diameter comparison, the Lovász and Cayley Hamiltonian conjectures, Chen–Quimpo Hamiltonicity for finite abelian Cayley graphs, and representation-theoretic eigenvalues of conjugacy-class Cayley graphs.

- [Finite Cayley graphs are vertex-transitive](cayley-graph-vertex-transitivity.md)
- [Connected components and connectedness criterion for finite Cayley graphs](cayley-graph-connectedness-criterion.md)
- [Diameter and uniform eccentricity of a finite Cayley graph](cayley-graph-distance-and-word-length.md)
- [Moore bound for finite regular Cayley graphs](moore-bound-for-finite-cayley-graphs.md)
- [Undirected Schreier coset multigraph of a finite group](schreier-coset-graph.md)
- [Quotient projection bounds Schreier graph diameter by Cayley graph diameter](schreier-graph-diameter-upper-bound.md)
- [Lovász's conjecture on Hamiltonian paths in vertex-transitive graphs](lovasz-hamiltonian-path-conjecture.md)
- [Cayley graph Hamiltonian cycle conjecture](cayley-hamiltonian-cycle-conjecture.md)
- [Connected Cayley graphs of finite abelian groups are Hamiltonian](abelian-cayley-graphs-are-hamiltonian.md)
- [Eigenvalues of conjugacy-class Cayley graphs via irreducible characters](diaconis-shahshahani-conjugacy-class-cayley-eigenvalues.md)

## Related topics

- [Spectral expansion of finite Cayley graphs](../spectral-expansion-of-finite-cayley-graphs/README.md): Kazhdan constants, abelian non-expansion, Alon–Roichman random expanders, Kassabov's theorem, and spectral comparison.
- [Algebraic graph theory](../../../GraphTheory/algebraic-graph-theory/README.md): Cayley digraphs, vertex-transitive graphs, integral Cayley graphs, and Bourgain–Gamburd spectral expansion.
- [Fourier transform on finite groups](../../../RepresentationTheory/finite-group-representations/fourier-transform-on-finite-groups/README.md): class-function transforms and Schur's lemma behind conjugacy-class Cayley spectra.

## In Mathlib

- [Undirected multiplicative Cayley graph](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Cayley.lean#L35 "SimpleGraph.mulCayley")
- [Graph extended diameter and diameter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Diam.lean#L128 "SimpleGraph.ediam")
- [Graph girth and diameter-girth inequality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Girth.lean#L152 "SimpleGraph.girth_le_two_mul_diam_add_one")
- [Word length in a generating family](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Group/WordMetric.lean#L61 "Monoid.WordMetric.wordLength")
- [Directed Schreier quiver of a group action](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Quiver/Schreier.lean#L66 "Quiver.SchreierGraph")

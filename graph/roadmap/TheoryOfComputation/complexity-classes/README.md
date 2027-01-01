# Complexity classes

Definitions of time and space complexity on machine models (P, NP, PSPACE, EXP, L, NL, the polynomial hierarchy, FPT and W[1]), polynomial-time encodings and reductions, simulation overheads, Blum measures, and inclusions and collapses among deterministic and nondeterministic classes (Savitch, Immerman–Szelepcsényi, Karp–Lipton, Ladner, Mahaney). Randomized, counting, circuit and quantum classes have their own fields.

- [Blum complexity measures](blum-complexity-measures/README.md)
- [Machine models and simulation overheads](machine-models-and-simulation-overheads/README.md)
- [Polynomially bounded functions](polynomially-bounded-functions/README.md)
- [The classes P, NP and coNP](the-classes-p-np-and-conp/README.md)
- [Mahaney's theorem](mahaney-s-theorem/README.md)
- [Time and space complexity classes](time-and-space-complexity-classes/README.md)
- [Encoded quantum circuit semantics](encoded-quantum-circuit-semantics/README.md)
- [Containments between time and space classes](containments-between-time-and-space-classes/README.md)
- [Parameterized complexity](parameterized-complexity/README.md)
- [Polynomial hierarchy](polynomial-hierarchy/README.md)
- [Immerman-Szelepcsenyi theorem: NL = coNL](immerman-szelepcsenyi.md)
- [Karp-Lipton theorem: NP in P/poly collapses PH](karp-lipton.md)
- [Ladner's theorem: NP-intermediate languages exist](ladner.md)
- [Savitch's theorem: NPSPACE = PSPACE](savitch.md)
- [Acceptance within a storage bound](acceptance-within-a-storage-bound.md)
- [Savitch's decision procedure for measurable storage bounds](savitch-measurable-storage-decision.md)
- [Savitch's quadratic storage simulation](savitch-quadratic-storage-simulation.md)

- [Search problems and TFNP](total-search-problems/README.md)
- [Space and time complexity](space-and-time-complexity/README.md)
- [Parameterized vertex cover](parameterized-vertex-cover/README.md)
- [Catalytic space, tree evaluation and treewidth](catalytic-space-and-tree-evaluation/README.md)
- [TFNP hierarchies and range avoidance](tfnp-hierarchies-and-avoidance/README.md)
- [Weisfeiler–Leman complexity](weisfeiler-leman-complexity/README.md)
- [Finding certificates under the assumption that P equals NP](exists-certificate-finder-of-p-eq-np.md)
- [Advice supplied by a single real constant](real-advice-stream/README.md)
- [Reductions to any nontrivial language characterize P](two-word-reductions/README.md)
- [Unary languages in P with polynomial advice](unary-advice/README.md)

[Parameterized complexity](parameterized-complexity/README.md) asks how running time depends on a parameter as well as on the input size. For [Vertex Cover](parameterized-vertex-cover/README.md), the parameter is a budget: can we choose at most $k$ vertices so that every edge has a chosen endpoint? The kernelization examples use this budget to simplify the instance. By contrast, [treewidth](../fine-grained-complexity/parameterized-treewidth-and-kernelization/README.md) measures the structure of the input graph, not the size of the solution we seek.

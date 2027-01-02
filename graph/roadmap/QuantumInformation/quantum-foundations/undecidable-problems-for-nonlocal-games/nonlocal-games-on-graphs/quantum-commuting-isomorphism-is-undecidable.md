# Quantum commuting isomorphism of graphs is undecidable

No algorithm decides, given two finite graphs $G$ and $H$, whether they are quantum commuting isomorphic, that is, whether the $(G,H)$-isomorphism game has a perfect commuting-operator strategy.

**Theorem (Atserias, Mančinska, Roberson, Šámal, Severini and Varvitsiotis).** The problem of deciding, for finite undirected loopless simple graphs $G$ and $H$, whether $G \cong_{qc} H$ ([quantum commuting isomorphism](quantum-commuting-isomorphism-of-graphs.md)) is undecidable (Corollary 6.9 of the source).

The same paper shows that there are graphs that are quantum commuting isomorphic but not quantum isomorphic (Corollary 6.8), and that nonsignaling isomorphism coincides with fractional isomorphism (Section 4). Some later literature states this result as the undecidability of quantum isomorphism; the result proved is for the commuting-operator model.

## Depends on

- [Quantum commuting isomorphism of graphs](quantum-commuting-isomorphism-of-graphs.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Existence of a perfect commuting-operator strategy for a linear system game is undecidable](../../tsirelson-problem-and-connes-embedding/perfect-commuting-operator-play-is-undecidable.md)
- [Perfect commuting strategies and the synchronous game algebra](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/perfect-strategies-and-synchronous-game-algebra.md)
- [Graph pair of a binary linear constraint system](binary-constraint-graph-pair.md)
- [Independence number of a homogeneous constraint graph](homogeneous-constraint-independence.md)
- [Tracial packing of a finite graph](tracial-packing-of-a-graph.md)

## Expansion

The [graph pair](binary-constraint-graph-pair.md) is computable from the finite binary system: enumerate all assignments on each constraint support, retain those of the required parity, and test retained pairs for disagreement on their common support. The [homogeneous graph has an independent set of size $m$](homogeneous-constraint-independence.md), where $m$ is the number of constraints, and [tracial packing](tracial-packing-of-a-graph.md) specifies the operator-algebraic witness used in the reverse implication.

The reduction in Theorem 6.5 still requires both implications. In the forward direction, pass from a perfect commuting-operator strategy for the game in which each player receives a constraint to a perfect strategy for the graph isomorphism game. In the reverse direction, use quantum commuting isomorphism and the homogeneous independent set to obtain a tracial packing of $G_{\mathcal F}$ of value $m$. Then use faithfulness to show that the projections at each constraint sum to the identity, and apply the synchronous-game trace criterion to obtain a perfect commuting-operator strategy. The additional equivalence in Theorem 6.5 with quantum commuting independence number $m$ is not needed for undecidability.

To apply the existing undecidability theorem for linear system games, the perfect commuting-operator equivalence between the two-constraint game and the constraint–variable game must also be accounted for; §6.1 cites this comparison. Once the game formulations are related and both implications are established, composing the computable graph construction with a hypothetical graph-isomorphism decider in the commuting-operator model would decide perfect commuting-operator play for linear system games.

## Sources

- Albert Atserias, Laura Mančinska, David E. Roberson, Robert Šámal, Simone Severini and Antonios Varvitsiotis, "Quantum and non-signalling graph isomorphisms", *Journal of Combinatorial Theory, Series B* 136:289–328, 2019, doi:[10.1016/j.jctb.2018.11.002](https://doi.org/10.1016/j.jctb.2018.11.002). Numbering of the version read, arXiv:1611.09837v3: Corollary 6.9, Corollary 6.8 and Theorem 6.5.
- William Slofstra, "Tsirelson's problem and an embedding theorem for groups arising from non-local games", *Journal of the American Mathematical Society* 33(1):1–56, 2020, doi:[10.1090/jams/929](https://doi.org/10.1090/jams/929), cited by the source for the undecidability of perfect commuting-operator play of linear system games (statement quoted in Section 6 of the first source).

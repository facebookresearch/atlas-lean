# Entangled 3SAT with every variable in five clauses is RE-hard

There is a constant $s < 1$ such that, for 3SAT instances in which every variable occurs in exactly five clauses, deciding whether the clause–variable game has quantum value 1 or at most $s$ is RE-hard.

**Theorem (Culf, Mastel, Paddock and Spirig).** Let 3SAT-5 be the set of 3SAT instances in which every variable appears in exactly 5 clauses. There is a constant $0 < s < 1$ such that it is RE-hard to decide, given a 3SAT-5 instance $B$, whether the clause–variable game of $B$ (the [constraint–variable game](constraint-system-games-and-entangled-csps.md) of $B$ with the uniform distribution on its clauses) has quantum value $1$ or at most $s$, promised that one of the two holds (Theorem 9 of arXiv:2510.03477v3).

The instances are given explicitly; the source proves the result in this direct presentation rather than for succinctly presented games, moving the exponential-time step into a padded version of the halting problem.

## Depends on

- [Constraint system games and entangled constraint satisfaction problems](constraint-system-games-and-entangled-csps.md)
- [Entangled strategies and the entangled value of a game](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [CNF formula](../../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md)

## Proof depends on

- [Entangled constraint satisfaction problems without a weak near-unanimity polymorphism are RE-complete in the non-TVF, Boolean and 3-coloring cases](entangled-csps-with-np-complete-constraints-are.md)
- [Explicit arithmetic constant-degree expanders on every number of vertices](../../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/explicit-and-random-expander-constructions/arithmetic-expanders-on-every-vertex-count.md)
- [The padded halting problem is RE-complete](the-padded-halting-problem-is-re-complete.md)
- [Reduction from padded halting to explicit entangled 3SAT](reduction-from-padded-halting-to-explicit-entangled-3sat.md)
- [Spectral expansion of the cycle](../../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/explicit-and-random-expander-constructions/spectral-expansion-of-the-cycle.md)
- [Occurrence-graph replacement of a constraint system](occurrence-graph-replacement-of-a-constraint-system.md)
- [Tracial defect as squared disagreement in a constraint–variable game](tracial-defect-in-a-constraint-variable-game.md)
- [Rounding projection-valued measurements on a spectral expander](rounding-pvms-on-a-spectral-expander.md)
- [Two-clause 3CNF gadget for Boolean equality](two-clause-3cnf-gadget-for-boolean-equality.md)

## Expansion

The [occurrence-graph replacement](occurrence-graph-replacement-of-a-constraint-system.md) defines the unweighted construction. The [tracial defect identity](tracial-defect-in-a-constraint-variable-game.md) and [expander rounding lemma](rounding-pvms-on-a-spectral-expander.md) are ingredients for comparing strategies before and after replacement. The [Boolean equality gadget](two-clause-3cnf-gadget-for-boolean-equality.md) gives the two clauses used in the final encoding. Specify a normalized sampling rule for the weighted replacement, and prove its soundness for regular multigraphs with loops and parallel edges. Establish the gadget's quantitative defect bound and verify exactly five clause incidences per variable after the cycle replacement and gadget encoding, including for small occurrence counts.

- Prove that a $(d,\lambda)$-[expander family](../../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/explicit-and-random-expander-constructions/spectral-expanders-and-expander-families.md) exists for some integer $d$ and some $\lambda>0$ (used without proof in Culf, Mastel, Paddock and Spirig, 2026, Theorem 25, citing O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new constant-degree expanders and extractors*, 2000).

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, "The quantum smooth label cover problem is undecidable", in *53rd International Colloquium on Automata, Languages, and Programming (ICALP 2026)*, Leibniz International Proceedings in Informatics 374, Schloss Dagstuhl, 2026, article 71, pp. 71:1–71:23, doi:10.4230/LIPIcs.ICALP.2026.71; read as arXiv:2510.03477v3, <https://arxiv.org/abs/2510.03477v3>: Section 2 (nonlocal games, constraint system games), Theorem 9 (Section 3) and its proof in Section 4 (Theorem 21, citing Culf and Mastel, Definition 22 and the remark after it on the padded halting problem, Lemma 23 on its reduction, Definition 24 and Theorem 25 on expander families, and Theorem 33 on the soundness of the expander replacement).

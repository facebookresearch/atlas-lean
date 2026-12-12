# The trace-equation solution automaton detects solvability and infinitude

The trim solution automaton is nonempty exactly when the constrained trace equation is solvable, and it has a directed cycle exactly when the equation has infinitely many solutions.

Let $\mathcal A$ be the [trim trace-equation solution automaton](trace-equation-solution-automaton.md). Then the input equation has a solution if and only if $\mathcal A$ has an accepting path. It has infinitely many distinct solution tuples if and only if $\mathcal A$ contains a directed cycle.

For the cycle-to-infinitude direction, every directed cycle lies on an accepting path because $\mathcal A$ is trim. A cycle cannot consist only of compression transitions, since those strictly decrease the state weight and final states have no outgoing transitions; hence traversing the cycle repeatedly makes the recovered solution weight unbounded. Conversely, if the finite automaton were acyclic, it would have only finitely many accepting paths, and [completeness](trace-equation-solution-automaton-is-complete.md) would leave only finitely many solution tuples.

## Depends on

- [The trace-equation solution automaton](trace-equation-solution-automaton.md)

## Proof depends on

- [The trace-equation solution automaton is sound](trace-equation-solution-automaton-is-sound.md)
- [The trace-equation solution automaton is complete](trace-equation-solution-automaton-is-complete.md)

## Sources

- Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016), https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Theorem 1 and the final paragraph of Section 4.1
- Volker Diekert, Artur Jeż, Manfred Kufleitner, Alexander Thumm, "Solutions of word equations over partially commutative structures", International Journal of Algebra and Computation (2026), https://doi.org/10.1142/S0218196726500402; read as arXiv:1603.02966v4, https://arxiv.org/abs/1603.02966v4, Theorem 21 and the cycle argument in the final four paragraphs of Section 15

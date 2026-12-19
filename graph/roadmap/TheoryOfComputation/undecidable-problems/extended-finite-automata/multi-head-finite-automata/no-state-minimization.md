# No state minimization algorithm for multi-head finite automata

Fix an integer $k \ge 2$. Choose one of the four classes of $k$-head finite
automata by fixing the direction of motion (one-way or two-way) and the
transition convention (deterministic or nondeterministic).

No algorithm takes every automaton in that class to an automaton in the same
class over the same alphabet that accepts the same language and has the fewest
states among all such automata.

## Depends on

- [Multi-head finite automata](multi-head-finite-automata.md)

## Proof depends on

- [Language tests for multi-head finite automata are not semi-decidable](non-semidecidable-language-tests.md)
- [Decidable predicates are recognizable by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable-2.md)

## Sources

- M. Holzer, M. Kutrib and A. Malcher, [*Multi-Head Finite Automata: Characterizations, Concepts and Open Problems*](https://arxiv.org/pdf/0906.3051v1), EPTCS 1 (2009), 93–107, p. 99, Theorem 17 and the sentence preceding it.

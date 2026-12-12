# Deterministic state complexity of a regular language

Let $L$ be a regular language over a finite alphabet $\Sigma$. Its *deterministic state complexity* $\mathrm{sc}(L)$ is the minimum number of states among the complete deterministic finite automata (DFAs) that accept exactly $L$. In other words, it is the number of states of the minimal DFA for $L$. Completeness means that every state has a transition on every letter of $\Sigma$.

## Depends on

- [Minimized DFA](../minimization/minimal-deterministic-automaton/minimized-dfa.md)

## Proof depends on

None.

## Sources

- Arto Salomaa, Kai Salomaa and Taylor J. Smith, “Descriptional Complexity of Finite Automata – Selected Highlights”, *Fundamenta Informaticae* 191 (2024), 231–237, [§3, p. 233](https://arxiv.org/pdf/2301.03708v4#page=3).
- Yuan Gao, Nelma Moreira, Rogério Reis and Sheng Yu, “A Survey on Operational State Complexity”, *Journal of Automata, Languages and Combinatorics* 21, 251–310, [§§1–2, pp. 2, 4 of the author version](https://arxiv.org/pdf/1509.03254v1#page=2), for the complete-DFA convention.

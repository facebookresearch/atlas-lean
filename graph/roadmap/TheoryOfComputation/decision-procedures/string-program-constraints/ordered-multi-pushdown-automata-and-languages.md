# Ordered multi-pushdown automata and languages

An *$m$-ordered multi-pushdown automaton* ($m$-OMPA), for $m \ge 1$, is a finite-state input automaton equipped with $m$ stacks in a fixed order. A transition may pop from stack $j$ only when stacks $1, \dots, j-1$ are empty; stacks after $j$ are inaccessible to that pop, while the transition may push finite words onto the stacks. Transitions may read an input letter or $\varepsilon$. A word is accepted when a run starts in an initial state with all stacks empty, consumes the word, and ends in a final state with all stacks empty.

An *ordered multi-pushdown language* (OMPL) is a language accepted by some ordered multi-pushdown automaton. A one-stack OMPA is an ordinary pushdown automaton.

## Depends on

- [Pushdown automaton](../../context-free-languages/grammars-and-pushdown-automata/pushdown-automata/pda.md)

## Proof depends on

None.

## Sources

- P. A. Abdulla, M. F. Atig, V. Dave and S. N. Krishna, "On the separability problem of string constraints", 31st International Conference on Concurrency Theory (CONCUR 2020), LIPIcs 171, Article 16, 2020, doi:[10.4230/LIPIcs.CONCUR.2020.16](https://doi.org/10.4230/LIPIcs.CONCUR.2020.16): Section 4, "Ordered Multi Pushdown Automata" (definition, configurations and acceptance).

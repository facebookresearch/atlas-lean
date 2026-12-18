# Nondeterministic finite automata

Given an alphabet $A$ and a state type $S$, a nondeterministic automaton specifies a set of starting states, a set of accepting states, and a set of possible next states for each pair of a current state and an input letter. The data need not have finitely many states.

## Idea

Two different runs can read the same word. Following all of them amounts to keeping a set of current states rather than choosing a single path in advance.

## Statements

- [Set-valued transitions and initial states](set-valued-transitions-and-initial-states.md) (`NFA`)

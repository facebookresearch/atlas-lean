# Deterministic finite automata

Given an alphabet $A$ and a state type $S$, a deterministic automaton consists of a transition $S\times A\to S$, one initial state in $S$, and a subset of accepting states. The structure itself allows arbitrary state types; finite-state results impose finiteness separately.

## Idea

Each input letter selects just one next state. Reading a word therefore traces one path, even when two different input words end in the same state.

## Statements

- [Deterministic transition data](deterministic-transition-data.md) (`DFA`)

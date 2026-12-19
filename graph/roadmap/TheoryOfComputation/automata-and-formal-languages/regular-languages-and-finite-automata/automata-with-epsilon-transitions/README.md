# Automata with epsilon transitions

Over an alphabet $A$ and a state type $S$, an epsilon nondeterministic automaton specifies sets of starting and accepting states and, for each state, a set of successors for each letter or for a separate no-letter label. No finiteness assumption on $S$ is part of this data.

## Idea

The no-letter label is not an extra character in the word: a run may traverse several such transitions before it consumes the first input symbol.

## Statements

- [Nondeterministic automata with epsilon transitions](transitions-that-need-not-consume-a-letter.md) (`εNFA`)

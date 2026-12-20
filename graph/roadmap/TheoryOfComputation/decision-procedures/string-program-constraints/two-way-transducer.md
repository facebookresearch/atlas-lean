# Transition table of a two-way finite transducer

For a finite state set $Q$ and a
finite alphabet $A$ shared by input and output, the machine has one initial state, a set of
final states and a finite set of transitions. Each transition specifies a source state, a
scanned symbol, a direction, a target state and a word over $A$ to emit. Symbols are letters
or two distinct markers tagged by their side. At either marker the head must move inward
and the emitted word must be empty. Multiple choices and missing transitions are allowed.

## Sources

- [T. Chen et al., *Decision procedures for path feasibility of string-manipulating programs with complex operations* (Definitions 4.1 and 4.3)](<https://arxiv.org/abs/1811.03167v1>) (not read; unverified).

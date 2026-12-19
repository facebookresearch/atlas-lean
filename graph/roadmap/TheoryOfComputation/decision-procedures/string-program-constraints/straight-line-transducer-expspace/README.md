# Straight-line transducer constraints

The straight-line satisfiability problem is [EXPSPACE-complete](expspace-completeness.md), even for functional transducers. Every satisfiable instance has [one simultaneous assignment with doubly exponentially bounded word lengths](simultaneous-witness-bound.md).

Concatenation can duplicate an earlier word, so a finite-state transducer alone cannot generally express the same assignment. The proof introduces fresh pieces for each word and splits the automaton and transducer runs at the boundaries of those pieces. A guessed choice of boundaries reduces the problem to a forest of binary transducer constraints.

- [Copy counts and dimension of a straight-line constraint](copy-counts-and-dimension.md)
- [Exponential bound on the copy dimension](exponential-copy-dimension-bound.md)
- [Copy variables for eliminating concatenation](copy-decomposition.md)
- [Splitting an accepting transducer run at input cuts](splitting-transducer-runs.md)
- [Splitting an accepting automaton run along word pieces](splitting-nfa-runs.md)
- [The copy translation preserves assignments after reassembly](assignment-preserving-copy-translation.md)
- [Each chosen copy branch is an acyclic conjunction](acyclic-copy-branches.md)
- [Exponentially sized acyclic branches for full straight-line constraints](exponential-acyclic-branches.md)
- [Exponential-space decision for straight-line transducer constraints](expspace-upper-bound.md)
- [Doubly exponential simultaneous witnesses for straight-line constraints](simultaneous-witness-bound.md)
- [Straight-line satisfiability is EXPSPACE-hard with functional transducers](functional-transducer-hardness.md)
- [Straight-line transducer satisfiability is EXPSPACE-complete](expspace-completeness.md)

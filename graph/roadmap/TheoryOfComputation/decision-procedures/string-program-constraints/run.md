# Runs of a two-way finite transducer

On an input $w$ of length $n$, a finite run
reaches state $q$ at position $i$ with accumulated output $v$. Positions $0$ and $n+1$
hold the left and right markers; positions $1$ through $n$ hold the letters in order.
The run begins in the initial state at position $0$ with empty output. Each step takes a
transition for the current state and scanned symbol, moves one cell in its direction,
enters its target state and appends its output word. Runs need not be maximal.

## Sources

- [T. Chen et al., *Decision procedures for path feasibility of string-manipulating programs with complex operations* (runs following Definition 4.3)](<https://arxiv.org/abs/1811.03167v1>) (not read; unverified).

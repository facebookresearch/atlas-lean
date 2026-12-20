# Acceptance inside a binary work window

Start with an all-zero one-sided work tape and both heads at zero. The input head stays between
zero and the right endmarker. A word is accepted within $w+1$ work cells if some finite branch
sequence reaches an accepting label without moving the work head past $w$. An attempted overflow
is disallowed, not clamped to the last work cell. A zero-step accepting path is permitted.

## Sources

- Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft, §4.4, proof of Theorem 4.16, pp. 85–86, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source represents the machine configuration graph by an implicit adjacency matrix. The within-window path semantics for the machine is defined here.

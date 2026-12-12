# Progress measures are the pre-fixed points of the progress operator

For a parity game, a
tree `t` and a number `h`, a map `μ` from positions to the leaves of `t` and the top element `⊤` is
a progress measure over `t` exactly when it is a pre-fixed point of the progress operator `O_t`,
`O_t(μ) ≤ μ` for the pointwise order, and `O_t` is monotone for that order. The priority of a
position is read as the priority of each move from it.

Source's version: Fearnley and Fijalkow state this for a tree of height `h` and parity games with
priorities in `{1, …, 2h}` on their edges, where a progress measure is defined as a pre-fixed point
of `O_t`.

## Sources

- N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026, numbering of arXiv:2305.10546v2 (the version read), Chapter 2 (J. Fearnley and N. Fijalkow, "Parity games"), Section 2.5, "Progress measures", p. 86.

# Two-counter machines reduce to satisfiability of spatial MLSL

For every deterministic two-counter machine one can effectively construct a spatial MLSL formula that is satisfiable exactly when the machine has a halting run from the initial configuration.

A *two-counter machine* $C = (Q, q_0, q_{\mathrm{fin}}, I)$ has a finite set $Q$ of states, an initial state $q_0$, a final state $q_{\mathrm{fin}}$ and a set $I$ of instructions, at most one per nonfinal state, acting on configurations $(q, c_1, c_2)$ with $q \in Q$ and $c_1, c_2 \in \mathbb N$. For the first counter, an instruction $q\,c_1{+} \to q_j$ takes $(q, c_1, c_2)$ to $(q_j, c_1 + 1, c_2)$, and an instruction $q\,c_1{-} \to q_j, q_n$ takes $(q, 0, c_2)$ to $(q_j, 0, c_2)$ and $(q, c + 1, c_2)$ to $(q_n, c, c_2)$; the instructions for the second counter are analogous. A *run* from the initial configuration is a sequence of configurations $(q_0, 0, 0) \to \cdots \to (q_{p+1}, c_{p+1}, c'_{p+1})$ in which each step is an instance of an instruction of $I$; it is *halting* if $q_{p+1} = q_{\mathrm{fin}}$.

**Proposition (Linker and Hilscher).** For every deterministic two-counter machine $C$ there is an effectively constructible closed formula $\mathit{halt}(C)$ of spatial [MLSL](multi-lane-spatial-logic.md), such that $C$ has a halting run if and only if $\mathit{halt}(C)$ is satisfiable. Satisfiability ranges over traffic snapshots on a finite highway with enough lanes to encode the states and realize the claims, with a view and a sensor function. The formula binds all its variables, so the initial valuation is immaterial.

## Depends on

- [Multi-lane spatial logic](multi-lane-spatial-logic.md)

## Proof depends on

None.

## Proof sketch

The paper adapts Zhou, Hansen and Sestoft’s Duration Calculus reduction, which uses four blocks of length $k$ per configuration. Linker and Hilscher’s spatial MLSL encoding instead uses **five** such blocks: a claim–reservation–claim start marker, the first counter, a claim, the second counter, and a final claim. The lane containing the block encodes the control state. Counter values are represented by separated reservations of distinct cars, rather than by multiple reservations of one car. The formula enforces the initial configuration, spacing $5k$, instruction transitions, and a final state. A satisfying model determines a halting run, and the converse builds a snapshot with prescribed perceived car lengths from a halting run. The reduction can use $k=1$.

## Sources

- S. Linker and M. Hilscher, "Proof Theory of a Multi-Lane Spatial Logic", *Logical Methods in Computer Science* 11(3), 2015, paper 4, <https://doi.org/10.2168/LMCS-11(3:4)2015>; numbers from arXiv:1504.06986v2, <https://arxiv.org/abs/1504.06986v2>: Section 3: Table 1, pp. 10–11, the construction on pp. 11–13, and Proposition 3.1 and its proof on pp. 13–15.
- C. Zhou, M. R. Hansen and P. Sestoft, "Decidability and undecidability results for duration calculus", in *STACS 93*, Lecture Notes in Computer Science 665, Springer, 1993, pp. 58–68, <https://doi.org/10.1007/3-540-56503-5_8>: the encoding of two-counter machines adapted in the proof; as credited by Linker and Hilscher in Section 3.

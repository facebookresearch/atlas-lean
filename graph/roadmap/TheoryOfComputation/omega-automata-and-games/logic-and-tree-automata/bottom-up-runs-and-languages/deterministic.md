# Determinism of a bottom-up finite tree automaton

A [bottom-up finite tree automaton](../bottom-up-finite-tree-automata.md) $A = (Q, \mathcal{F}, Q_f, \Delta)$
is *deterministic* (a DFTA) if, for each symbol $f \in \mathcal{F}$ of arity $n$ and each ordered
tuple $(q_0, \ldots, q_{n-1})$ of states in $Q$, there is at most one $q \in Q$ for which
$f(q_0, \ldots, q_{n-1}) \to q$ belongs to $\Delta$. This includes the empty tuple when $n = 0$.
A transition need not exist.

See [uniqueness of deterministic bottom-up runs](../run-unique.md).

## Sources

- H. Comon et al., *Tree Automata Techniques and Applications*, 2008, <https://inria.hal.science/hal-03367725>, Section 1.1 (not read; unverified).

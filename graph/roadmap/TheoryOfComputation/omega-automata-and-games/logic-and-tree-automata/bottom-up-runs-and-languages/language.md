# Language of a bottom-up finite tree automaton

Let $A = (Q, \mathcal{F}, Q_f, \Delta)$ be a [bottom-up finite tree automaton](../bottom-up-finite-tree-automata.md).
A [run](is-run.md) $r$ on a ground term $t$ over $\mathcal{F}$ is *successful* if its root state
$r(\varepsilon)$ belongs to $Q_f$. The automaton *accepts* $t$ if at least one such run is successful.
Its language $L(A)$ consists of exactly the ground terms it accepts.

## Sources

- H. Comon et al., *Tree Automata Techniques and Applications*, 2008, <https://inria.hal.science/hal-03367725>, Section 1.1 (not read; unverified).

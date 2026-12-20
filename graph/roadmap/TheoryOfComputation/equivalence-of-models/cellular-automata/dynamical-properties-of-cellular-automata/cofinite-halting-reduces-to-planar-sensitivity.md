# Cofinite halting reduces to sensitivity of the rectangular-tape automaton

For the machine $M_e$ at index $e$ in an effective enumeration, let $W_e$ be the natural-number inputs on which it halts. The finite rule of the planar [rectangular-tape automaton $G_e$](rectangular-tape-automaton.md) is effectively constructed from the finite transition table of $M_e$. It satisfies

$$
\mathbb N\setminus W_e\text{ is finite}\quad\Longleftrightarrow\quad G_e\text{ is sensitive to initial conditions}.
$$

If $W_e$ is cofinite, all sufficiently large tape inputs halt. The proof starts from finite configurations in the blank background; after defective zones have been erased, it uses exterior particles to initiate and advance the accessible computations. It runs one tape at a time to avoid tentacle conflicts. A sufficiently large enclosing loop can be erased by a halting computation, permitting an exterior disturbance to enter. This excludes arbitrarily large blocking patterns. If $W_e$ is not cofinite, unboundedly large inputs have non-halting computations; the proof uses rectangular loops for these inputs to protect arbitrarily large interiors and produce arbitrarily large blocking patterns. The directions concern sensitivity for all configurations of the full shift, not a decision restricted to finite configurations.

## Depends on

- [Favereau and Salo's rectangular-tape automaton](rectangular-tape-automaton.md)
- [Sensitivity and equicontinuity of cellular automata](sensitivity-and-equicontinuity-of-cellular-automata.md)

## Proof depends on

- [Finite rectangular-tape configurations stabilize to loops and tentacles](rectangular-tape-zones-stabilize.md)
- [Exterior particle routing around stabilized rectangular tapes](exterior-particle-routing-around-rectangular-tapes.md)
- [Non-sensitivity is equivalent to arbitrarily large blocking patterns](non-sensitivity-and-large-blocking-patterns.md)

## Sources

- T. Favereau and V. Salo, "Descriptive Complexity of Sensitivity of Cellular Automata", in *Cellular Automata and Discrete Complex Systems*, Springer, 2025, pp. 123–138, [doi:10.1007/978-3-032-01570-9_9](https://doi.org/10.1007/978-3-032-01570-9_9); read in [arXiv:2504.05012v2](https://arxiv.org/abs/2504.05012v2), §4.2, the construction, Lemma 9 and the use of Lemma 9 in the proof of Theorem 4.

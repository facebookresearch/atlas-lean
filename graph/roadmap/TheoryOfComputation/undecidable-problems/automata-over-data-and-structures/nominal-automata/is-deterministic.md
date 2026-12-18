# Deterministic nominal automaton

Let $\mathbb{A}$ be a set of atoms (with decidable equality). A [nondeterministic nominal automaton](nominal-automata-and-residual-nominal-automata.md) $\mathcal{A} = (\Sigma, Q, I, F, \delta)$ over $\mathbb{A}$ is deterministic if there exists a state $q_0 \in Q$ such that $I = \{q_0\}$ and for every state $q \in Q$ and every letter $a \in \Sigma$ there is a unique state $q' \in Q$ with $(q, a, q') \in \delta$. In particular, the initial-state condition requires $Q$ to be nonempty, and when $\Sigma = \emptyset$ the transition condition holds vacuously.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, pp. 29:1–29:28, doi:10.46298/lmcs-18(1:29)2022 (arXiv:1910.11666v7): Section 2.4, Definition 2.7 (p. 29:6).

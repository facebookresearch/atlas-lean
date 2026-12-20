# Realizability arena

A weighted automaton whose letters and states are split between an environment and a controller, with transitions
alternating between them.

**Definition.** Let $\Sigma_I$ (the environment's letters) and $\Sigma_O$ (the controller's letters) be alphabets, with a
stop symbol $\dashv \in \Sigma_O$, and let $\Sigma = \Sigma_I \sqcup \Sigma_O$ be their disjoint union. A *realizability
arena* is a [Weighted automaton with a terminal symbol](weighted-automaton-with-a-terminal-symbol.md)
$A = (Q, q_I, F, \delta, \gamma)$ over $\Sigma$, with terminal symbol $\dashv$, together with a split of its states into the
controller's states $Q_O$ and the environment's states $Q_I = Q \setminus Q_O$, such that

- final states belong to the environment: $F \subseteq Q_I$;
- every transition goes from $Q_O$ on a letter of $\Sigma_O$ to $Q_I$, or from $Q_I$ on a letter of $\Sigma_I$ to $Q_O$:
  $\delta \subseteq (Q_O \times \Sigma_O \times Q_I) \cup (Q_I \times \Sigma_I \times Q_O)$.

The initial state may lie in either part. The source uses finite alphabets and finitely many states; here the alphabets
and the states are arbitrary, with finitely many final states and transitions.

## Sources

- E. Filiot, R. Gentilini, J.-F. Raskin, "Quantitative languages defined by functional automata", *Logical Methods in Computer Science* 11(3), article 14 (2015), [arXiv:1111.0862v4](https://arxiv.org/abs/1111.0862v4): Section 5, p. 16 (the arena of the realizability game).

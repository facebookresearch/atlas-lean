# Quantitative language realizability

A weighted automaton on a realizability arena is realizable for a threshold $\nu \ge 0$ when the controller has a
winning strategy in its realizability game.

**Definition.** Let $V \in \{\mathrm{Sum}, \mathrm{Avg}, \mathrm{Ratio}\}$, let $A$ be a [Realizability arena](realizability-arena.md)
whose weights are those of $V$ and whose set of states is finite, with decidable equality of states and of letters, and let $\nu \ge 0$ be a rational threshold. Then $A$ is
*realizable* for $\nu$ if there is a controller strategy that is a
[Winning controller strategy](winning-controller-strategy.md) for $\nu$: against every environment strategy, the play, in
which the environment and the controller alternate letters, the environment first, stops (the controller plays $\dashv$)
and its outcome $w$ has $L_A(w) > \nu$. The *quantitative language realizability problem* asks, given $A$ and $\nu$,
whether $A$ is realizable for $\nu$.

## Sources

- E. Filiot, R. Gentilini, J.-F. Raskin, "Quantitative languages defined by functional automata", *Logical Methods in Computer Science* 11(3), article 14 (2015), [arXiv:1111.0862v4](https://arxiv.org/abs/1111.0862v4): Section 5, p. 17 (the quantitative language realizability problem).

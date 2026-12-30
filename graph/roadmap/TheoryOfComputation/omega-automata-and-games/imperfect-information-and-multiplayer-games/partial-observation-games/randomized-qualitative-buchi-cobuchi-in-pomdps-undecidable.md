# Randomized almost-sure coBüchi and positive Büchi winning in POMDPs are undecidable

Encode the finite [partially observable Markov decision processes](plays-strategies-and-winning/pomdp.md) (finite [partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md) with rational transition probabilities in which player $2$ has a single action), together with an initial state $s_*$ and a set $T$ of states, as natural numbers by a structural encoding: one that lists the states, actions, observations, transition probabilities, $s_*$ and $T$, is primitive recursive and has primitive recursive decoding. No multi-stack machine [decides](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), for such $(G, s_*, T)$:

1. whether player $1$ has a [randomized](plays-strategies-and-winning/strategy.md) [observation-based strategy](plays-strategies-and-winning/observation-based.md) that is [almost-sure winning](plays-strategies-and-winning/almost-sure-winning.md) from $s_*$ for the [coBüchi objective](plays-strategies-and-winning/co-buchi.md) $\mathrm{coBuchi}(T)$;
2. whether player $1$ has a randomized observation-based strategy that is [positive winning](plays-strategies-and-winning/positive-winning.md) from $s_*$ for the [Büchi objective](plays-strategies-and-winning/buchi.md) $\mathrm{Buchi}(T)$.

Both stay undecidable when $T$ is restricted to unions of observations of player $1$, so that the objective is [visible to player 1](plays-strategies-and-winning/visible.md).

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)
- [Partially observable Markov decision processes](plays-strategies-and-winning/pomdp.md)
- [Randomized strategies](plays-strategies-and-winning/strategy.md)
- [Observation-based strategies of player 1](plays-strategies-and-winning/observation-based.md)
- [Büchi objectives](plays-strategies-and-winning/buchi.md)
- [coBüchi objectives](plays-strategies-and-winning/co-buchi.md)
- [Objectives visible to player 1](plays-strategies-and-winning/visible.md)
- [Almost-sure winning](plays-strategies-and-winning/almost-sure-winning.md)
- [Positive winning](plays-strategies-and-winning/positive-winning.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Pure observation-based strategies are as strong as randomized ones in POMDPs](randomness-for-free-in-pomdp-strategies.md)

## Expansion

A good expansion adds a page, from a source that settles it, stating the pure case for finite POMDPs, including $T$ a union of observations of player $1$, which the source credits to Baier, Bertrand and Größer (p. 21); with [Pure observation-based strategies are as strong as randomized ones in POMDPs](randomness-for-free-in-pomdp-strategies.md) it gives this page.

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, *Randomness for free*, Information and Computation 245:3–16, 2015, doi:10.1016/j.ic.2015.06.003; read as arXiv:1006.0673v3, <https://arxiv.org/abs/1006.0673v3>, whose page numbers are used: §4, the paragraph before Corollary 1 (pp. 21–22) and Corollary 1 (p. 22).
- C. Baier, N. Bertrand and M. Größer, *On decision problems for probabilistic Büchi automata*, Foundations of Software Science and Computational Structures (FoSSaCS 2008), Lecture Notes in Computer Science 4962, pp. 287–301, Springer, 2008, doi:10.1007/978-3-540-78499-9_21, cited by the source for the emptiness problems (not read; unverified).

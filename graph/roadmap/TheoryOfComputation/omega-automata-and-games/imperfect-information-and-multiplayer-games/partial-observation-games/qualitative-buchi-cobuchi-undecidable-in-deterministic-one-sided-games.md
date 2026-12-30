# Qualitative Büchi and coBüchi objectives are undecidable in deterministic games with one-sided partial observation

Consider finite [turn-based](plays-strategies-and-winning/turn-based.md) [games of partial observation](partial-observation-stochastic-games-and-qualita.md) $G$ with [deterministic](plays-strategies-and-winning/deterministic.md) transitions in which player $2$ has [complete observation](plays-strategies-and-winning/complete-observation-2.md), so that the observation of player $2$ determines the state ([one-sided complete observation](plays-strategies-and-winning/one-sided-complete-observation.md)), each with an initial state $s_*$ and a set $T$ of states, encoded as natural numbers by a structural encoding: one that lists the states, actions, observations, transitions, $s_*$ and $T$, is primitive recursive and has primitive recursive decoding. Strategies are [randomized](plays-strategies-and-winning/strategy.md), and winning is judged against every [observation-based strategy of player 2](plays-strategies-and-winning/observation-based-2.md). No multi-stack machine [decides](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) either of the following questions about $(G, s_*, T)$:

1. does player $1$ have an [observation-based strategy](plays-strategies-and-winning/observation-based.md) that is [almost-sure winning](plays-strategies-and-winning/almost-sure-winning.md) from $s_*$ for the [coBüchi objective](plays-strategies-and-winning/co-buchi.md) $\mathrm{coBuchi}(T)$?
2. does player $1$ have an observation-based strategy that is [positive winning](plays-strategies-and-winning/positive-winning.md) from $s_*$ for the [Büchi objective](plays-strategies-and-winning/buchi.md) $\mathrm{Buchi}(T)$?

Both questions stay undecidable when $T$ is restricted to unions of observations of player $1$, which makes the objective [visible to player 1](plays-strategies-and-winning/visible.md).

## Remarks

The source's claims beyond the statement above. The source recalls that, when player $1$ is restricted to pure strategies, solving these games for parity objectives is EXPTIME-complete (p. 22).

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)
- [Turn-based games](plays-strategies-and-winning/turn-based.md)
- [Deterministic games](plays-strategies-and-winning/deterministic.md)
- [One-sided complete observation](plays-strategies-and-winning/one-sided-complete-observation.md)
- [Complete observation for player 2](plays-strategies-and-winning/complete-observation-2.md)
- [Randomized strategies](plays-strategies-and-winning/strategy.md)
- [Observation-based strategies of player 1](plays-strategies-and-winning/observation-based.md)
- [Observation-based strategies of player 2](plays-strategies-and-winning/observation-based-2.md)
- [Büchi objectives](plays-strategies-and-winning/buchi.md)
- [coBüchi objectives](plays-strategies-and-winning/co-buchi.md)
- [Objectives visible to player 1](plays-strategies-and-winning/visible.md)
- [Almost-sure winning](plays-strategies-and-winning/almost-sure-winning.md)
- [Positive winning](plays-strategies-and-winning/positive-winning.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Randomized almost-sure coBüchi and positive Büchi winning in POMDPs are undecidable](randomized-qualitative-buchi-cobuchi-in-pomdps-undecidable.md)
- [Probabilistic transitions can be removed from turn-based games in which player 2 has complete observation](probabilistic-states-removed-in-one-sided-turn-based-games.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The source derives this from its Corollary 1 and Theorem 5 (p. 22). A good expansion adds a page stating the form of the projected objective $\varphi'$ of the map on the page [removing probabilistic transitions](probabilistic-states-removed-in-one-sided-turn-based-games.md) when $\varphi$ is $\mathrm{Buchi}(T)$ or $\mathrm{coBuchi}(T)$: again a Büchi, respectively coBüchi, objective of $G'$ whose target set is computable from $G$ and $T$, and is a union of observations of player $1$ in $G'$ when $T$ is one in $G$. The source gives no argument for this last part.

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, *Randomness for free*, Information and Computation 245:3–16, 2015, doi:10.1016/j.ic.2015.06.003; conference version in *Mathematical Foundations of Computer Science 2010*, Lecture Notes in Computer Science 6281, pp. 246–257, Springer, 2010, doi:10.1007/978-3-642-15155-2_23; read as arXiv:1006.0673v3, <https://arxiv.org/abs/1006.0673v3>, whose page numbers are used: §2, games of partial observation, strategies, objectives and qualitative winning (pp. 4–7); §4, Corollary 2 and the paragraph before it (p. 22).

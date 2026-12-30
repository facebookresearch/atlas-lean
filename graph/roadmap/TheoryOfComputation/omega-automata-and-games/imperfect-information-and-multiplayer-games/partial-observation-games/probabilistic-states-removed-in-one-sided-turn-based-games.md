# Probabilistic transitions can be removed from turn-based games in which player 2 has complete observation

There is a map $G \mapsto G'$ that sends each finite [turn-based](plays-strategies-and-winning/turn-based.md) [partial-observation stochastic game](partial-observation-stochastic-games-and-qualita.md) $G$ in which player $2$ has [complete observation](plays-strategies-and-winning/complete-observation-2.md), with state set $S$ and rational transition probabilities, to a finite turn-based game $G'$ with [deterministic](plays-strategies-and-winning/deterministic.md) transitions in which player $2$ has complete observation and whose state set $S'$ contains $S$. The map is computable when games are encoded as natural numbers by a structural encoding, one that lists the states, actions, observations and transition probabilities, is primitive recursive and has primitive recursive decoding: some multi-stack machine [sends the code of $G$ to the code of $G'$](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md). The source fixes no encoding; the page assumes one of this kind. For every measurable objective $\varphi \subseteq S^\omega$, let $\varphi'$ be the objective made of the plays of $G'$ whose sequence of visits to states of $S$ is infinite and belongs to $\varphi$. Then for every state $s \in S$, every real number $\eta$ and each comparison $\bowtie$ among $\gt$ and $\ge$: player $1$ has an [observation-based strategy](plays-strategies-and-winning/observation-based.md) $\sigma$ in $G$ with $\Pr^{\sigma, \pi}_s(\varphi) \bowtie \eta$ for every [observation-based strategy](plays-strategies-and-winning/observation-based-2.md) $\pi$ of player $2$ exactly when player $1$ has an observation-based strategy $\sigma'$ in $G'$ with $\Pr^{\sigma', \pi'}_s(\varphi') \bowtie \eta$ for every observation-based strategy $\pi'$ of player $2$. Here $\Pr^{\sigma, \pi}_s$ is the [play law](plays-strategies-and-winning/play-law.md) from $s$ under the two strategies, and strategies are [randomized](plays-strategies-and-winning/strategy.md).

With $\eta = 1$ and $\ge$, and with $\eta = 0$ and $\gt$, the map preserves the existence of [almost-sure winning](plays-strategies-and-winning/almost-sure-winning.md) and of [positive winning](plays-strategies-and-winning/positive-winning.md) observation-based strategies of player $1$ from each state of $G$.

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)
- [Turn-based games](plays-strategies-and-winning/turn-based.md)
- [Complete observation for player 2](plays-strategies-and-winning/complete-observation-2.md)
- [Deterministic games](plays-strategies-and-winning/deterministic.md)
- [Randomized strategies](plays-strategies-and-winning/strategy.md)
- [Observation-based strategies of player 1](plays-strategies-and-winning/observation-based.md)
- [Observation-based strategies of player 2](plays-strategies-and-winning/observation-based-2.md)
- [Play laws](plays-strategies-and-winning/play-law.md)
- [Almost-sure winning](plays-strategies-and-winning/almost-sure-winning.md)
- [Positive winning](plays-strategies-and-winning/positive-winning.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Games of partial observation reduce to games with interaction separation](games-reduce-to-interaction-separation.md)
- [Threshold-preserving reductions between games of partial observation](threshold-preserving-reductions.md)
- [Turing computable equals recursive](../../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)
- [Computable functions are closed under composition](../../../computability/computable-functions-are-closed-under-composition.md)

## Expansion

A good expansion adds pages for two statements:

1. there is a computable map $G \mapsto G'$ that sends each partial-observation stochastic game $G$ with [interaction separation](interaction-separation.md) in which player $2$ has complete observation, with state set $S$, to a partial-observation stochastic game $G'$ with deterministic transitions in which player $2$ has complete observation and whose state set contains $S$, such that the map is [threshold-preserving](threshold-preserving-reductions.md) and $G'$ is turn-based whenever $G$ is; the source states this as a case of its Theorem 5 (p. 15);
2. the composite of two threshold-preserving maps is threshold-preserving, the projected objective of a projected objective being the projected objective of the first one.

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, *Randomness for free*, Information and Computation 245:3–16, 2015, doi:10.1016/j.ic.2015.06.003 (not read; unverified); read in arXiv:1006.0673v3, <https://arxiv.org/abs/1006.0673v3>, whose page numbers are used: §3, reductions and threshold preservation (p. 9), Theorem 2 (p. 10) and Theorem 5 (p. 15).

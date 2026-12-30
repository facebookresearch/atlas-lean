# Pure observation-based strategies are as strong as randomized ones in POMDPs

Let $G$ be a [partially observable Markov decision process](plays-strategies-and-winning/pomdp.md), a [partial-observation stochastic game](partial-observation-stochastic-games-and-qualita.md) in which player $2$ has a single action, let $s_*$ be a state of $G$ and $\varphi$ a measurable objective, and write $\Pr^{\sigma}_{s_*}(\varphi)$ for the probability, under the [play law](plays-strategies-and-winning/play-law.md) of $G$, that the play from $s_*$ under a strategy $\sigma$ of player $1$ satisfies $\varphi$. Then:

1. the supremum of $\Pr^{\sigma}_{s_*}(\varphi)$ over all [randomized](plays-strategies-and-winning/strategy.md) [observation-based strategies](plays-strategies-and-winning/observation-based.md) $\sigma$ of player $1$ equals its supremum over the [pure](plays-strategies-and-winning/pure-strategy.md) observation-based strategies of player $1$;
2. if some randomized observation-based strategy of player $1$ attains this supremum, or is [almost-sure winning](plays-strategies-and-winning/almost-sure-winning.md) for $\varphi$ from $s_*$, or is [positive winning](plays-strategies-and-winning/positive-winning.md) for $\varphi$ from $s_*$, then some pure observation-based strategy of player $1$ has the same property.

Here almost-sure winning means $\Pr^{\sigma}_{s_*}(\varphi) = 1$, and positive winning means $\Pr^{\sigma}_{s_*}(\varphi) > 0$.

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)
- [Partially observable Markov decision processes](plays-strategies-and-winning/pomdp.md)
- [Randomized strategies](plays-strategies-and-winning/strategy.md)
- [Pure strategies](plays-strategies-and-winning/pure-strategy.md)
- [Observation-based strategies of player 1](plays-strategies-and-winning/observation-based.md)
- [Play laws](plays-strategies-and-winning/play-law.md)
- [Almost-sure winning](plays-strategies-and-winning/almost-sure-winning.md)
- [Positive winning](plays-strategies-and-winning/positive-winning.md)

## Proof depends on

- [A pure observation-based strategy does as well as a randomized one in a POMDP](pure-strategies-do-as-well-as-randomized-in-pomdps.md)

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, *Randomness for free*, Information and Computation 245:3–16, 2015, doi:10.1016/j.ic.2015.06.003; read as arXiv:1006.0673v3, <https://arxiv.org/abs/1006.0673v3>, whose page numbers are used: §4, Theorem 7, obtained there from Lemma 1, pp. 18–21.

# A pure observation-based strategy does as well as a randomized one in a POMDP

Let $G$ be a finite [partially observable Markov decision process](plays-strategies-and-winning/pomdp.md): a [partial-observation stochastic game](partial-observation-stochastic-games-and-qualita.md) in which player $2$ has a single action. Let $s_*$ be a state of $G$ and $\varphi$ a measurable objective, that is, a measurable set of infinite sequences of states. For a strategy $\sigma$ of player $1$, write $\Pr^{\sigma}_{s_*}(\varphi)$ for the probability, under the [play law](plays-strategies-and-winning/play-law.md) of $G$, that the play from $s_*$ in which player $1$ follows $\sigma$ satisfies $\varphi$.

Each [randomized](plays-strategies-and-winning/strategy.md) [observation-based strategy](plays-strategies-and-winning/observation-based.md) $\sigma$ of player $1$ is matched by a [pure](plays-strategies-and-winning/pure-strategy.md) observation-based strategy $\sigma'$ of player $1$ that does at least as well:

$$
\Pr^{\sigma}_{s_*}(\varphi) \le \Pr^{\sigma'}_{s_*}(\varphi).
$$

## Remarks

The source's claims beyond the statement above. The source proves this for POMDPs with countably many states as well (Lemma 1, p. 18).

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)
- [Partially observable Markov decision processes](plays-strategies-and-winning/pomdp.md)
- [Randomized strategies](plays-strategies-and-winning/strategy.md)
- [Pure strategies](plays-strategies-and-winning/pure-strategy.md)
- [Observation-based strategies of player 1](plays-strategies-and-winning/observation-based.md)
- [Play laws](plays-strategies-and-winning/play-law.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, *Randomness for free*, Information and Computation 245:3–16, 2015, doi:10.1016/j.ic.2015.06.003; read as arXiv:1006.0673v3, <https://arxiv.org/abs/1006.0673v3>, whose page numbers are used: §4, Lemma 1 and its proof, pp. 18–21.

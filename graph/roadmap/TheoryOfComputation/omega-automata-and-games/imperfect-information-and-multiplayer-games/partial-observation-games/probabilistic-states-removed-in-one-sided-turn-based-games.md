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

None.

## Expansion

The source proves this within its Theorem 5 for turn-based games with one-sided complete observation, building $G'$ so that player $2$ keeps complete observation (pp. 14–16), with the notion of a threshold-preserving reduction defined on p. 9. A good expansion states, as separate pages:

1. the reduction of its Theorem 2 to games with interaction separation, in which the players choose only at deterministic states and every probabilistic state is independent of the actions (p. 10);
2. the reduction of its Theorem 3 to games in which every probabilistic state moves to each of $n$ listed successors with probability $1/n$ (p. 12);
3. a page defining the gadget of Theorem 5 for a game in which player $2$ has complete observation (pp. 15–16, Figure 7), and a page stating that replacing each probabilistic state by it is threshold-preserving (p. 15);
4. the computability of the composed map, and the form of $\varphi'$ when $\varphi$ is a Büchi or coBüchi objective whose target set is a union of observations of player $1$, as the source uses it for its Corollary 2 (p. 22).

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, *Randomness for free*, Information and Computation 245:3–16, 2015, doi:10.1016/j.ic.2015.06.003; read as arXiv:1006.0673v3, <https://arxiv.org/abs/1006.0673v3>, whose page numbers are used: §3, reductions and threshold preservation (p. 9), Theorem 2 (p. 10), Theorem 3 (p. 12), and Theorem 5 with its proof and Figure 7 (pp. 14–16).

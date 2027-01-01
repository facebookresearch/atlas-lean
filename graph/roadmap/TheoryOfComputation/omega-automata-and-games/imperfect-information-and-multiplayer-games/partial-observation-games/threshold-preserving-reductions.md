# Threshold-preserving reductions between games of partial observation

Let $G$ and $G'$ be [partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md) whose state sets satisfy $S \subseteq S'$. For an objective $\varphi \subseteq S^\omega$, the *projected objective* $\varphi' \subseteq S'^\omega$ is the set of sequences of states of $G'$ whose subsequence of states in $S$ is infinite and belongs to $\varphi$.

A map that sends each game $G$ of a class of games to a game $G'$ with $S \subseteq S'$ is *threshold-preserving* if the following holds for every game $G$ of the class, every measurable objective $\varphi \subseteq S^\omega$ with its projected objective $\varphi'$, every state $s \in S$, every real number $\eta$ and each comparison $\bowtie$ among $\gt$ and $\ge$: player $1$ has an [observation-based strategy](plays-strategies-and-winning/observation-based.md) $\sigma$ in $G$ with $\Pr^{\sigma, \pi}_s(\varphi) \bowtie \eta$ for every [observation-based strategy](plays-strategies-and-winning/observation-based-2.md) $\pi$ of player $2$ exactly when player $1$ has an observation-based strategy $\sigma'$ in $G'$ with $\Pr^{\sigma', \pi'}_s(\varphi') \bowtie \eta$ for every observation-based strategy $\pi'$ of player $2$. Here strategies are [randomized](plays-strategies-and-winning/strategy.md), and $\Pr^{\sigma, \pi}_s(\varphi)$ is the probability, under the [play law](plays-strategies-and-winning/play-law.md) from $s$, that the sequence of states of the play lies in $\varphi$.

## Remarks

The source's claims beyond the statement above. The source notes that a threshold-preserving reduction preserves, from each state of $S$, the existence of [almost-sure winning](plays-strategies-and-winning/almost-sure-winning.md) (take $\eta = 1$ and $\ge$) and of [positive winning](plays-strategies-and-winning/positive-winning.md) (take $\eta = 0$ and $\gt$) observation-based strategies of player $1$ (p. 9).

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)
- [Randomized strategies](plays-strategies-and-winning/strategy.md)
- [Observation-based strategies of player 1](plays-strategies-and-winning/observation-based.md)
- [Observation-based strategies of player 2](plays-strategies-and-winning/observation-based-2.md)
- [Play laws](plays-strategies-and-winning/play-law.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, *Randomness for free*, Information and Computation 245:3–16, 2015, doi:10.1016/j.ic.2015.06.003 (not read; unverified); read in arXiv:1006.0673v3, <https://arxiv.org/abs/1006.0673v3>, whose page numbers are used: §3, the notions of a reduction, of the projection of objectives and of a threshold-preserving reduction (p. 9).

# Polynomial-time solvability of simple stochastic games

Can the value threshold problem for a finite [simple stochastic game](../../../omega-automata-and-games/quantitative-games/stochastic-arenas-and-games.md), asking whether Max's optimal winning probability from a designated start vertex is at least $1/2$, be decided in polynomial time in the size of the arena?

In a Condon simple stochastic game, the arena is a finite directed graph partitioned into Max, Min, and binary $1/2$-random vertices together with sinks $\mathrm{Win}$ and $\mathrm{Lose}$, normalized so that $\mathrm{Win}$ is the unique almost-surely winning vertex and $\mathrm{Lose}$ is the unique vertex with value $0$. Because both players admit pure positional optimal strategies and the resulting linear systems have rational solutions of polynomial bit length, the threshold problem lies in $\mathrm{NP} \cap \mathrm{coNP}$, in $\mathrm{UP} \cap \mathrm{coUP}$, and in the total search class $\mathrm{UEOPL}$.

## Depends on

- [Stochastic arenas, stochastic reachability games and simple stochastic games](../../../omega-automata-and-games/quantitative-games/stochastic-arenas-and-games.md)
- [The complexity class P](../../the-classes-p-np-and-conp/p.md)

## Proof depends on

None.

## Expansion

A good expansion still adds separate settled pages for Condon's proof that the threshold problem lies in $\mathrm{NP} \cap \mathrm{coNP}$ and for subexponential randomized algorithms (Ludwig). The value bit-length bound, strategy improvement, the steps that reduce parity, mean-payoff and discounted-payoff games to simple stochastic games, and the reduction to semidefinite feasibility have pages of their own, listed under Related topics. This page stays a question until a settling source resolves it.

## What would settle it

Either a deterministic algorithm deciding whether $\mathrm{val}(v) \ge 1/2$ in time polynomial in the number of vertices of the simple stochastic game (with binary-encoded arena description), or a proof that no polynomial-time algorithm exists under an established complexity assumption. Subexponential randomized algorithms, algorithms polynomial only for bounded numbers of random vertices, or reductions to problems not known to lie in P (such as SDP feasibility) do not settle it.

## Status

The cited sources list polynomial-time solvability of simple stochastic games as open in 2025–2026; this page does not certify its present status. Parity, mean-payoff, and discounted-payoff games reduce in polynomial time to simple stochastic games, and Bodirsky, Loho, and Skomra (ICALP 2025) give a polynomial-time reduction from simple stochastic games (and stochastic mean-payoff games) to semidefinite programming feasibility.

## Related topics

- [Values of stochastic reachability games are rationals with small denominators](../../../omega-automata-and-games/quantitative-games/stochastic-reachability-game-values-are-rationals-with-small-denominators.md)
- [Strategy improvement for stochastic reachability games](../../../omega-automata-and-games/quantitative-games/strategy-improvement-for-stochastic-reachability-games.md)
- [Stopping simple stochastic games reduce to semidefinite feasibility](../../../omega-automata-and-games/quantitative-games/stopping-simple-stochastic-games-reduce-to-semidefinite-feasibility.md)
- [Stochastic reachability games reduce to simple stochastic games](../../../omega-automata-and-games/quantitative-games/stochastic-games-reduce-to-simple-stochastic-games.md): the reduction from discounted-payoff games
- [Parity games reduce to mean-payoff games](../../../omega-automata-and-games/quantitative-games/parity-games-reduce-to-mean-payoff-games.md)
- [Discounted payoff approximates mean payoff](../../../omega-automata-and-games/quantitative-games/discounted-payoff-approximates-mean-payoff.md)

## Sources

- M. Bodirsky, G. Loho and M. Skomra, "Reducing Stochastic Games to Semidefinite Programming", *52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025)*, LIPIcs 334, Schloss Dagstuhl, 2025, pp. 145:1–145:15, doi:10.4230/LIPIcs.ICALP.2025.145, HAL version hal-05388185v1, <https://laas.hal.science/hal-05388185v1>: Abstract and Section 1 (simple stochastic games listed among the tropical-geometry cluster of problems not known to be in P, and their reduction to SDP feasibility).
- N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026, doi:10.1017/9781009500678 (numbering of arXiv:2305.10546v2, 2025), Chapter 7 (N. Bertrand, P. Bouyer, N. Fijalkow and M. Skomra, "Stochastic games"): Definitions 7.4 and 7.5 (normalised and simple stochastic games) and Section 7.6 (reduction from discounted-payoff games).

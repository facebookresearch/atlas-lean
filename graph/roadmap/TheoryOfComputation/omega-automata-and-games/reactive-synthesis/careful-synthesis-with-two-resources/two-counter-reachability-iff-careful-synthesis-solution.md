# A two-counter automaton reaches its target with zero counters exactly when its careful synthesis game has a solution

Let $\Gamma = (L, \delta, l_0)$ be a [$2$-counter automaton](../../../equivalence-of-models/counter-machines/counter-automata-with-guards.md) and $t \in L$ a location such that every location other than $t$ is the source of some transition. Then the following are equivalent:

1. the reachability problem $(\Gamma, t)$ has a positive answer: some finite run of $\Gamma$ ends in $t$ with both counters $0$;
2. [careful cooperative rational synthesis](../careful-cooperative-rational-synthesis-with-comm.md) has a solution in the [careful synthesis game](careful-synthesis-game-of-a-two-counter-automaton.md) $G_{\Gamma,t}$ with its cost function $c_{\Gamma,t}$, Player 1's objective $\Diamond W_1$, Player 2's objective $\Diamond W_2 \vee \Diamond W'_2$ and the global specification $\Diamond W_1$: some strategy profile $\sigma$ has an outcome that keeps both resources nonnegative and visits $W_1$, and for each player $i$ and every strategy $\sigma'_i$ of player $i$, if the outcome of $(\sigma_{-i}, \sigma'_i)$ keeps both resources nonnegative and meets player $i$'s objective, then the outcome of $\sigma$ meets player $i$'s objective.

## Depends on

- [Counter automata with guards and their reachability problem](../../../equivalence-of-models/counter-machines/counter-automata-with-guards.md)
- [Careful cooperative rational synthesis with common resources](../careful-cooperative-rational-synthesis-with-comm.md)
- [The careful synthesis game of a two-counter automaton](careful-synthesis-game-of-a-two-counter-automaton.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [The eventually operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/eventually.md)
- [Disjunction in LTL](../../../../Logic/temporal-logic/linear-temporal-logic/or.md)
- [Satisfaction of LTL formulas on runs](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies-2.md)

## Proof depends on

None.

## Sources

- R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj and N. Troquard, "Careful autonomous agents in environments with multiple common resources", in *Proceedings of the Second Workshop on Agents and Robots for reliable Engineered Autonomy (AREA 2022)*, Electronic Proceedings in Theoretical Computer Science 362, pp. 3–14, 2022, doi:10.4204/EPTCS.362.3; read as arXiv:2207.09707v1, the proceedings' typeset version with its page numbers: Section 3.2, Proposition 4 and its proof (pp. 9–10).

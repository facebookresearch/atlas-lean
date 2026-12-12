# Almost-sure coBüchi and positive Büchi winning with blind pure strategies are undecidable

Consider concurrent stochastic games with imperfect information as in [partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md), played by Eve and Adam with [pure](plays-strategies-and-winning/pure-strategy.md) observation-based strategies. A strategy of Eve is *almost-surely winning* (respectively *positively winning*) for a [Büchi](plays-strategies-and-winning/buchi.md) or [coBüchi](plays-strategies-and-winning/co-buchi.md) objective if every strategy of Adam gives the objective probability $1$ (respectively strictly positive probability).

**Theorem.** The decision problems whether Eve almost-surely wins a given coBüchi game, or positively wins a given Büchi game, are undecidable, even if the set of actions of Adam is a singleton and Eve observes nothing, so that all states are indistinguishable to her.

## Proof

Let $\mathcal{A}$ be a probabilistic automaton on $\omega$-words. Consider the concurrent game with imperfect information in which Adam plays no role, the actions of Eve are the letters of the input alphabet of $\mathcal{A}$, the states are those of $\mathcal{A}$, all states are equivalent for Eve, and the transition function mimics the one of $\mathcal{A}$. Since Eve observes nothing, a pure strategy $\varphi$ of Eve can be described by an infinite word $u_\varphi$, the $i$-th letter being the $i$-th action she plays, and $\varphi$ is almost-surely (respectively positively) winning if and only if a run of $\mathcal{A}$ on $u_\varphi$ is accepting with probability $1$ (respectively strictly positive probability). The undecidability follows from the undecidability of the emptiness problem for coBüchi probabilistic automata with the almost-sure semantics and for Büchi probabilistic automata with the positive semantics, due to Baier, Bertrand and Größer. $\square$

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)
- [Pure strategies](plays-strategies-and-winning/pure-strategy.md)
- [Büchi objectives](plays-strategies-and-winning/buchi.md)
- [coBüchi objectives](plays-strategies-and-winning/co-buchi.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- A. Carayol, C. Löding and O. Serre, "Pure strategies in imperfect information stochastic games", *Fundamenta Informaticae* 160(4):361–384, 2018, doi:10.3233/FI-2018-1687; read in arXiv:1506.09140v2, Section 3 (p. 5): Theorem 1 and its proof, which rests on the undecidability of the emptiness problem for probabilistic Büchi and coBüchi automata of C. Baier, N. Bertrand and M. Größer, "On decision problems for probabilistic Büchi automata", *FoSSaCS 2008*, LNCS 4962, pp. 287–301 (not read here).

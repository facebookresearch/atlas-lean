# Positive winning of safety games with pure strategies is undecidable under imperfect information

For concurrent stochastic games with imperfect information and pure observation-based strategies, no algorithm decides whether the first
player has a strategy that keeps the play safe with positive probability against every opponent, even when that player observes nothing.

Consider [partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md) and their [observation-based strategies](plays-strategies-and-winning/observation-based.md),
with both players restricted to *pure* observation-based strategies, and with players observing their own actions. For a set $F$ of states, the *safety* objective requires that no state
of $F$ is ever visited, and the *coBüchi* objective that states of $F$ are visited only finitely often. A pure strategy $\sigma$ of player $1$ (Eve) *positively wins* if every pure
observation-based strategy $\pi$ of player $2$ (Adam) gives the objective positive probability, and *almost-surely wins* if every such $\pi$ gives it probability $1$.

**Theorem.** For concurrent stochastic games with imperfect information, with pure observation-based strategies:

1. it is undecidable whether Eve positively wins a given safety game, and whether she positively wins a given coBüchi game, even when Eve observes nothing (all states look
   the same to her);

2. it is undecidable whether Eve almost-surely wins a given coBüchi game, and whether she positively wins a given Büchi game, even when Adam has a single action.

In contrast, the source shows that, for pure strategies, positive winning of reachability games is decidable when Adam is perfectly informed, and almost-sure winning of
Büchi games is decidable when Adam is perfectly informed or more informed than Eve.

## Proof

Item 2 is the theorem on [almost-sure coBüchi and positive Büchi winning with blind pure strategies](blind-pure-strategies-make-almost-sure-cobuchi-undecidable.md): it holds even when Eve observes nothing and Adam has a single action.

For item 1, take a [probabilistic automaton game](probabilistic-automaton-games-and-the-value-1-problem.md) $\mathbb{G}$. By the [modified Hide-or-Run game](the-modified-hide-or-run-game-encodes-the-value-1-problem.md), Eve positively wins the safety game $\mathbb{G}'_{HR}$, in which all states are indistinguishable for her, if and only if in $\mathbb{G}$ she has pure strategies with win probabilities arbitrarily close to $1$ strictly from below; and since its final states are sinks, the same holds for the coBüchi objective with the same final states. Since it is undecidable whether such strategies exist in $\mathbb{G}$, which reduces from the value $1$ problem for probabilistic automata, it is undecidable whether Eve positively wins a safety game, or a coBüchi game, even if all states look the same to her.

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)
- [Pure strategies](plays-strategies-and-winning/pure-strategy.md)
- [Observation-based strategies of player 1](plays-strategies-and-winning/observation-based.md)
- [Observation-based strategies of player 2](plays-strategies-and-winning/observation-based-2.md)
- [Büchi objectives](plays-strategies-and-winning/buchi.md)
- [coBüchi objectives](plays-strategies-and-winning/co-buchi.md)
- [Play laws](plays-strategies-and-winning/play-law.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Almost-sure coBüchi and positive Büchi winning with blind pure strategies are undecidable](blind-pure-strategies-make-almost-sure-cobuchi-undecidable.md)
- [Probabilistic automaton games and the value-1 problem](probabilistic-automaton-games-and-the-value-1-problem.md)
- [Positive winning of the modified Hide-or-Run game encodes the value-1 problem](the-modified-hide-or-run-game-encodes-the-value-1-problem.md)

## Sources

- A. Carayol, C. Löding and O. Serre, "Pure strategies in imperfect information stochastic games", *Fundamenta Informaticae* 160(4):361–384, 2018, doi:10.3233/FI-2018-1687; read in arXiv:1506.09140v2: Theorems 1 and 2 of Section 3 (Undecidability results) with their proofs and Lemma 1 (value 1), the definitions of Section 2, and Theorems 4 and 5 of Section 4 and Theorem 6 of Section 5 (the decidable cases), with the numbering of that version.

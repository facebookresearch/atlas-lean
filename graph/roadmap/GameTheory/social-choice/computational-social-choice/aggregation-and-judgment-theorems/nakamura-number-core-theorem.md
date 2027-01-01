# Nakamura's theorem on the core of simple games

A simple game always selects some undominated alternative, whatever the voters' strict preferences, exactly when the number of alternatives is smaller than the game's Nakamura number.

**Setting.** Let $G=(N,\mathcal W)$ be a simple game with Nakamura number $\nu(G)$ as in [Nakamura number of a simple game](nakamura-number-of-simple-game.md). Let $A$ be a finite nonempty set of alternatives and let $p=(\succ_i)_{i\in N}$ be a profile of linear orders on $A$. Alternative $y$ *dominates* $x$ at $p$, written $y\succ_p x$, if $\{i\in N : y\succ_i x\}\in\mathcal W$. The *core* is

$$
C(G,A,p)=\{x\in A : \text{there is no } y\in A \text{ with } y\succ_p x\}.
$$

**Theorem (Nakamura 1979).** The core $C(G,A,p)$ is nonempty for every profile $p$ of linear orders on $A$ if and only if

$$
|A|<\nu(G).
$$

In particular a collegial game ($\nu(G)=+\infty$) has a nonempty core on every finite set of alternatives, and the dominance relation $\succ_p$ is acyclic for all profiles on $A$ under the same condition.

*Proof idea.* If the core were empty with $|A|<\nu(G)$, the coalitions witnessing that each $x$ is dominated would share a voter, who would strictly improve on every alternative, which is impossible. If $|A|\ge\nu(G)$, arrange $\nu(G)$ alternatives on a cycle and let each voter rank them cyclically from an index whose winning coalition excludes that voter.

## Depends on

- [Nakamura number of a simple game](nakamura-number-of-simple-game.md)

## Proof depends on

- [Nakamura number of a simple game](nakamura-number-of-simple-game.md)

## Sources

- [Nakamura (1979), The vetoers in a simple game with ordinal preferences, International Journal of Game Theory 8, 55-61](https://doi.org/10.1007/bf01763051)

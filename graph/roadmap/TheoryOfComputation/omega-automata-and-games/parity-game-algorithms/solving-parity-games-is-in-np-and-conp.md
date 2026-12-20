# Solving parity games is in NP ∩ coNP

Given a finite [parity game](../parity-games/parity-game.md) with the max-parity winning condition, a position $v$ and a player, deciding whether that player wins from $v$ is in [NP](../../complexity-classes/the-classes-p-np-and-conp/np.md) $\cap$ [coNP](../../complexity-classes/the-classes-p-np-and-conp/co-np.md). The game is given by its finitely many positions, the owner and the priority of each position, with priorities in binary, and its moves. A certificate for either answer is a positional winning strategy of the corresponding player from $v$, which [exists](../parity-games/finite-parity-games-are-positionally-determined.md) because finite parity games are positionally determined. It is checked in polynomial time by computing the winning region of the one-player game that the strategy leaves to the opponent.

## Depends on

- [Parity game](../parity-games/parity-game.md)
- [Winning region of a parity game](../parity-games/winning-region.md)
- [The class NP](../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The class coNP](../../complexity-classes/the-classes-p-np-and-conp/co-np.md)

## Proof depends on

- [Finite parity games are positionally determined](../parity-games/finite-parity-games-are-positionally-determined.md)

## Expansion

This page becomes ready once:

- The winning regions of one-player parity games, in which every position is owned by the same player, are computable in polynomial time (proof prerequisite; not yet stated). The winning condition of such a game is already characterised, for priorities on edges, by [Satisfies Parity From iff all Reachable Closed Walks Even](satisfies-parity-from-iff-all-reachable.md): every infinite path from $v$ satisfies the max-parity condition if and only if every reachable nonempty closed walk has even largest priority. What remains is to decide that cycle condition in polynomial time. The source leaves the step as "a simple graph analysis that we do not detail here" (proof of Theorem 2.1).

## Sources

- N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026, doi:10.1017/9781009500678 (numbering of the version arXiv:2305.10546v2, 2025), Chapter 2 (J. Fearnley and N. Fijalkow, "Parity games"): Theorem 2.1, "Furthermore, solving parity games is in NP ∩ coNP.", and the end of its proof in Section 2.1: "The NP and coNP algorithms are the following: guess a winning positional strategy, and check whether it is winning by computing the winning regions of the one player game induced by the strategy. Guessing a strategy for Eve is a witness that the answer is yes so it yields an NP algorithm, and guessing a strategy for Adam yields a coNP algorithm."

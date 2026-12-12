# Blind mean-payoff games

In a blind mean-payoff game the first player chooses actions without seeing the states; the second player sees the current state and chooses the successor. The game has a finite set of states $Q$, an initial state $q_0$, a finite action alphabet $\Sigma$, a transition relation $\Delta\subseteq Q\times\Sigma\times Q$ and integer transition weights. Every state has a successor for every action. All states belong to the same observation class for the first player.

A pure blind strategy chooses the next action from the history of observations and the player's own actions. It therefore determines an infinite action word. A response chooses a legal successor after each finite play and the next action. For a blind strategy $\sigma$ and a response $\tau$, write $P(\sigma,\tau)$ for the payoff of their unique play: the limit inferior or the limit superior, according to the chosen convention, of the averages of its first $n$ transition weights as $n$ tends to infinity.

## Depends on

- [Arenas, strategies and memory structures](../../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md)
- [Mean-payoff objectives](../../quantitative-games/classical-quantitative-objectives.md)

## Proof depends on

None.

## Sources

- A. Degorre, L. Doyen, R. Gentilini, J.-F. Raskin and S. Toruńczyk, [“Energy and Mean-Payoff Games with Imperfect Information”](https://doi.org/10.1007/978-3-642-15205-4_22), CSL 2010, §2 (games, blind observations, strategies and payoffs).
- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, [“Mean-Payoff Automaton Expressions”](https://doi.org/10.1007/978-3-642-15375-4_19), CONCUR 2010; [full version](https://arxiv.org/abs/1006.1492v1), Appendix B, proof of Theorem 5 (words as blind strategies).

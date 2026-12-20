# Nash equilibria after enabled continuations

Let $\sigma$ be a profile of state-history strategies in a finite deterministic concurrent
terminal-reward game. Call a finite history **enabled** if its cylinder has positive probability
under $\sigma$ from its first state. Suppose $h$ is enabled and $\sigma$ is a Nash equilibrium
after $h$: conditional on $h$, no player can increase their expected reward by changing their
strategy on histories extending $h$ while the other players keep theirs. If $h'$ extends $h$
and has positive conditional probability given $h$, then $\sigma$ is a Nash equilibrium after
$h'$ as well. The statement concerns histories reached with positive probability, not arbitrary
off-path histories.

## Depends on

- [Concurrent terminal-reward games with state-based strategies](../concurrent-terminal-reward-games-with-state-based.md)
- [Probability of a finite state prefix](../concurrent-terminal-reward-game-model/prefix-probability.md)

## Proof depends on

None.

## Sources

- P. Bouyer, N. Markey and D. Stan, [*Mixed Nash Equilibria in Concurrent Terminal-Reward Games*](https://doi.org/10.4230/LIPIcs.FSTTCS.2014.351), FSTTCS 2014, §2, enabled histories and conditional probability (p. 354), Definition 4 and Lemma 5 (p. 355).

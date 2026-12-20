# A pure strategy can match a randomized POMDP strategy on a fixed objective

Let $G$ be a finite partially observable Markov decision process with state set $S$, with player 1 as the controller and player 2 having a single action. Fix an initial state $s_*$ and a Borel objective $E\subseteq S^\omega$, an event determined by the infinite sequence of states. For each randomized observation-based strategy $\sigma$ there exists a pure observation-based strategy $\tau$ such that

$$
\Pr_{s_*}^{\sigma}(E) \leq \Pr_{s_*}^{\tau}(E).
$$

Here each probability is taken under the play law for the indicated strategy. The strategy $\tau$ may depend on $s_*$, $E$ and $\sigma$. This is the finite-state case of the source's lemma, which also allows countable state spaces.

## Proof sketch

Chatterjee, Doyen, Gimbert and Henzinger fix the controller's random choices in advance. Each fixed sequence gives a pure strategy, still based only on the controller's observations and actions. Its success probability, averaged over the sequences, is the original success probability. Hence some fixed sequence does at least as well as $\sigma$.

## Depends on

- [Partially observable Markov decision processes](plays-strategies-and-winning/pomdp.md)
- [Observation-based strategies of player 1](plays-strategies-and-winning/observation-based.md)
- [Pure strategies](plays-strategies-and-winning/pure-strategy.md)
- [Probability laws of plays](plays-strategies-and-winning/play-law-2.md)

## Proof depends on

- [Averaging the play probabilities of pure strategies](averaging-pure-strategies.md)

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, [“Randomness for free”](https://doi.org/10.1016/j.ic.2015.06.003), *Information and Computation* 245 (2015), 3–16. [arXiv:1006.0673v3](https://arxiv.org/abs/1006.0673v3), §4, Lemma 1 and its proof, and Theorem 7(2) for the qualitative winning consequences.

# Synchronous quantum strategies and value

Let $\mathcal G=(Q,A,\pi,V)$ be a [synchronous game](game-graph-of-a-synchronous-game.md) with nonempty finite question and answer sets $Q$ and $A$, question distribution $\pi$ and acceptance predicate $V$. The rule on equal questions accepts exactly the pairs of equal answers.

A [finite-dimensional entangled strategy](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md) with conditional answer probabilities $p(a,b\mid q,r)$ is *synchronous* if

$$
p(a,b\mid q,q)=0\qquad(q\in Q,\ a,b\in A,\ a\ne b).
$$

This condition concerns the strategy even on pairs $(q,q)$ with $\pi(q,q)=0$. Write $\omega_s^*(\mathcal G)$ for the [synchronous value in the quantum model](../nonlocal-games-on-graphs/synchronous-values-of-the-3-coloring-game.md): the supremum of the winning probabilities of these strategies, with no bound on their finite dimensions.

## Depends on

- [Game graph of a synchronous game](game-graph-of-a-synchronous-game.md)
- [Entangled strategies and the entangled value of a game](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)
- [Synchronous values of the 3-coloring game](../nonlocal-games-on-graphs/synchronous-values-of-the-3-coloring-game.md)

## Proof depends on

None.

## Expansion

Compare this supremum with the normalized-trace supremum for [synchronous two-prover games](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-provers-and-the-halting-problem/synchronous-two-prover-games.md) when $\pi$ is symmetric and $\pi(q,q)>0$ at every question of positive marginal probability.

## Sources

- (Mančinska, Spaas, Spirig and Vernooij, 2025, arXiv:2505.05253v2, §2.2).

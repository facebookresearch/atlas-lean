# The fixed-point unfolding step for pLμ games

Let $\star X.G$, with $\star\in\{\mu,\nu\}$, be a normal-form pLμ formula on a PLTS with state set $P$, and fix an interpretation $\rho$. For each function $f:P\to[0,1]$, consider the evaluation game for $G$ with interpretation $\rho[f/X]$. The positions $\langle q,X\rangle$ are exits, paying $f(q)$. Suppose that for every $f$ the lower and upper values of this cut game agree at every entry $\langle p,G\rangle$, giving the common value function $T(f):P\to[0,1]$, and that $T$ is monotone for pointwise order.

In the evaluation game for $\star X.G$, each exit $\langle q,X\rangle$ instead returns by a forced move to $\langle q,G\rangle$. Both values from $\langle p,G\rangle$ in this restarted game equal $(\operatorname{lfp}T)(p)$ when $\star=\mu$, and $(\operatorname{gfp}T)(p)$ when $\star=\nu$.

**Strategy argument.** In the $\mu$ case, infinitely many restarts yield payoff $0$, since $X$ has the largest priority and it is odd; with finitely many restarts the payoff is the one from the last segment. Cutting at the first exit and valuing each exit by the corresponding lower (respectively upper) continuation value shows that each restarted value function is a fixed point of $T$. For this substitution one restricts strategies at the exit histories and pastes approximate continuations there, decomposing the expectation over the disjoint first-exit cylinders and the paths that never exit. Thus the lower value is at least $h=\operatorname{lfp}T$.

For the other bound, Player 2 uses an $\varepsilon/2^{k+1}$-optimal cut-game strategy for the terminal rewards $h$ on segment $k$, starting with $k=0$ and restarting the strategy at the new entry after each exit. Against any fixed opponent, the expected payoff contributed by paths with at most $n$ restarts is at most $h(p)+\sum_{k=0}^n\varepsilon/2^{k+1}$, by induction using the first-exit decomposition and $T(h)=h$. Taking the increasing limit is valid because the payoff is nonnegative and the omitted infinitely restarting paths pay $0$. Letting $\varepsilon$ decrease to $0$ bounds the upper value by $h$. For $\nu$, exchange the players and complement the payoff: infinitely many restarts pay $1$, and the argument bounds the original lower value from below by the greatest fixed point.

## Depends on

- [The pLμ evaluation game](plmu-evaluation-game.md)
- [Lower and upper values of a stochastic parity game](stochastic-parity-game-values.md)
- [Least fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)
- [Greatest fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md)

## Proof depends on

- [The least fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)
- [The greatest fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md)
- [Prefix independence of the largest infinitely occurring value](../../../../TheoryOfComputation/automata-and-formal-languages/omega-automata-and-timed-models/parity-condition-on-infinite-sequences/is-max-inf-occ-drop-iff.md): for infinite paths; a finite completed path keeps its final state and hence its terminal reward.

## Sources

- M. Mio, “On the equivalence of game and denotational semantics for the probabilistic μ-calculus”, *Logical Methods in Computer Science* 8(2:07) (2012), doi:[10.2168/LMCS-8(2:7)2012](https://doi.org/10.2168/LMCS-8(2:7)2012), §6, pp. 14–20 (the $\mu$ binder case, especially Eqs. (6.13)–(6.25) and Figs. 3–4; the $\nu$ case, p. 20).

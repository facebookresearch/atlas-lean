# Infinite two-counter computations reduce to Nash equilibria of simple stochastic multiplayer games

**Lemma (Ummels and Wojtczak).** From every deterministic [two-counter machine](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md) $\mathcal M$ one can compute a finite initialised [simple stochastic multiplayer game](stochastic-multiplayer-games-and-the-constrained.md) $(\mathcal G, v_0)$ with ten players, namely players $0$ and $1$ and players $A^t_j$ and $B^t_j$ for $j \in \{1, 2\}$ and $t \in \{0, 1\}$, such that these three conditions are equivalent:

1. $\mathcal M$ never halts, that is, its computation is infinite;
2. some pure Nash equilibrium of $(\mathcal G, v_0)$ lets player $0$ win almost surely;
3. some Nash equilibrium of $(\mathcal G, v_0)$ lets player $0$ win almost surely.

## Depends on

- [Stochastic multiplayer games and the constrained Nash equilibrium problem](stochastic-multiplayer-games-and-the-constrained.md)
- [Two-counter machines with increment, decrement and zero-test transitions](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md)

## Proof depends on

None.

## Expansion

The source's proof (Section 4.3, pp. 27–31, with Figure 8 on p. 28) has these steps, which a good expansion states as pages:

- It assumes, without loss of generality, that no zero test of $\mathcal M$ leads to a state that again performs a zero test. A page should give a computable transformation of deterministic two-counter machines that achieves this and keeps the computation infinite exactly when it was.
- The game is assembled from gadgets $S^t_{\gamma,q}$, $I^t_q$ and $C^t_{\gamma,j}$, one for each state $q$, each instruction $\gamma$ or the initial label $\mathrm{init}$, each counter $j$ and each parity $t$.
- Lemma 4.10 (p. 29).
- The implications (1 ⇒ 2), (2 ⇒ 3) and (3 ⇒ 1).

## Sources

- M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in stochastic multiplayer games*, Logical Methods in Computer Science 7(3), paper 20, 2011, doi:[10.2168/LMCS-7(3:20)2011](https://doi.org/10.2168/LMCS-7(3:20)2011); read as arXiv:1109.4017v2, <https://arxiv.org/abs/1109.4017v2>, which is the published version: Theorem 4.9 with its proof (pp. 27–31), with Figure 8 (p. 28) and Lemma 4.10 (p. 29).

# The pLμ evaluation game

Fix a probabilistic labelled transition system $\mathcal L$ with a countable label set, a state set $P$ of arbitrary cardinality and unrestricted transition relations. Let $F$ be a pLμ formula in normal form: each binder binds a distinct variable, and no variable is both free and bound. For a variable interpretation $\rho$, the evaluation game $\mathcal G^F_\rho$ is the stochastic parity game with positions $\langle p,G\rangle$ and $\langle d,G\rangle$, in disjoint copies, for process states $p$, distributions $d$ on $P$, and subformulas $G$ of $F$.

- At $\langle p,G\vee H\rangle$ Player 1, and at $\langle p,G\wedge H\rangle$ Player 2, chooses the position with $G$ or $H$ at $p$.
- At $\langle p,\langle a\rangle G\rangle$ Player 1, and at $\langle p,[a]G\rangle$ Player 2, chooses an $a$-transition $p\xrightarrow{a}d$ and moves to $\langle d,G\rangle$. At $\langle d,G\rangle$, Nature moves to $\langle q,G\rangle$ with probability $d(q)$ for $q$ in the support of $d$.
- At a position for a binder $\mu X.G$ or $\nu X.G$, or for its bound variable $X$, the only move is to $\langle p,G\rangle$. Player 1 owns the $\mu$ positions and Player 2 owns the $\nu$ positions. Player 1 owns free-variable positions by convention; they have no successor.

Assign a positive odd priority to each $\mu$-bound variable and a positive even priority to each $\nu$-bound variable, strictly larger for a binder than for any binder inside its body. A position for a bound variable has that variable's priority, and all other positions have priority $0$. A terminal free-variable position $\langle p,X\rangle$ pays $\rho(X)(p)$; a terminal diamond pays $0$ and a terminal box pays $1$.

## Depends on

- [The probabilistic (quantitative) modal μ-calculus pLμ](probabilistic-modal-mu-calculus.md)
- [Turn-based stochastic parity game](stochastic-parity-game.md)

## Sources

- M. Mio, “On the equivalence of game and denotational semantics for the probabilistic μ-calculus”, *Logical Methods in Computer Science* 8(2:07) (2012), doi:[10.2168/LMCS-8(2:7)2012](https://doi.org/10.2168/LMCS-8(2:7)2012), Definitions 2.1–2.2, pp. 3–4 (PLTSs); Definitions 3.2–3.3, p. 5 (normal form and subsumption); §5, p. 12 (arena, ownership, priorities and terminal rewards).

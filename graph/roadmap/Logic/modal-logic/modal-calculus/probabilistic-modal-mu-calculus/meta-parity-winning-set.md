# Winning set of a stochastic meta-parity game

In a stochastic meta-parity game each branching play is read as an ordinary two-player parity game on the tree it forms, and Player 1's objective is the set of branching plays in which Player 1 wins that inner game.

Let $\mathcal A=\langle (S,E),(S_1,S_2,S_N,B),\pi\rangle$ be a [stochastic tree game arena](stochastic-tree-game-arena.md), with completed paths $\mathcal P$ and branching plays $\mathcal{BP}$.

- A *parity assignment* is a map $\Omega\colon S\to\mathbb N$ with finite image. Its *parity set* $W_\Omega\subseteq\mathcal P$ contains a finite completed path when the priority of its last state is odd, and an infinite path $s_0s_1\cdots$ when the sequence $\Omega(s_0),\Omega(s_1),\dots$ satisfies the [even max-parity condition](../../../../TheoryOfComputation/omega-automata-and-games/parity-condition-on-infinite-sequences/parity-even.md), that is, the largest priority met infinitely often is even.
- A *player assignment* is a map $\mathrm{Pl}\colon B\to\{1,2\}$.

For a branching play $T$, the *inner game* $G_T$ is played on the tree $T$ by Player 1 and Player 2. A play starts at the root and stops at a leaf. At a node $\vec s$ that is not a leaf and has $\mathrm{last}(\vec s)\in B$, the player $\mathrm{Pl}(\mathrm{last}(\vec s))$ picks a child of $\vec s$; at any other node that is not a leaf, the play moves on to its unique child. The outcome is a branch of $T$, that is, a completed path in $\mathcal A$; Player 1 wins it when it lies in $W_\Omega$, and Player 2 wins it otherwise.

The *winning set* of $(\mathcal A,\Omega,\mathrm{Pl})$ is

$$
\Phi_{\Omega,\mathrm{Pl}}=\{\,T\in\mathcal{BP} : \text{Player 1 has a winning strategy in } G_T\,\}.
$$

Mio's two-player stochastic meta-parity game of $(\mathcal A,\Omega,\mathrm{Pl})$ has arena $\mathcal A$ and objective $\Phi_{\Omega,\mathrm{Pl}}$ for Player 1. Mio adds (p. 14) that this pair is a stochastic tree game in the sense of his Definition 4.8 only when $\Phi_{\Omega,\mathrm{Pl}}$ is universally measurable.

## Depends on

- [Stochastic tree game arenas and branching plays](stochastic-tree-game-arena.md)
- [Even max-parity condition](../../../../TheoryOfComputation/omega-automata-and-games/parity-condition-on-infinite-sequences/parity-even.md)

## Proof depends on

None.

## Sources

- M. Mio, "Probabilistic modal μ-calculus with independent product", *Logical Methods in Computer Science* 8(4:18) (2012), doi:[10.2168/LMCS-8(4:18)2012](https://doi.org/10.2168/LMCS-8(4:18)2012), read in the journal's own version posted as arXiv:1211.1511v2: §4.1, Definitions 4.15–4.18 and the paragraph after Definition 4.17, pp. 13–14.

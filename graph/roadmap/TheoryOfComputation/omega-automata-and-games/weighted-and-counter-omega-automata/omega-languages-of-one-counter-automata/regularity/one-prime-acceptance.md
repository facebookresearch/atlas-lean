# Turing machine acceptance of type $1'$

Let $M$ be a nondeterministic Turing machine with a finite input alphabet $\Sigma$, a finite tape alphabet containing $\Sigma$, a finite state set $Q$, an initial state $q_0$ and a designated set $F\subseteq Q$. On input $w\in\Sigma^\omega$, a run is an infinite sequence of configurations starting in state $q_0$ with tape $w$ and head at cell 1. Successive configurations follow a transition of $M$, which writes a tape symbol, chooses the next state, and moves the head left or right or leaves it in place.

The ω-language $L(M,F)$ for **$1'$-acceptance** consists of the words with at least one run satisfying all three conditions:

- For every $n\ge 1$, the head reaches a cell with index at least $n$ (completeness).
- No cell is visited infinitely often (nonoscillation).
- The state belongs to $F$ at **every** step, including the initial one.

## Depends on

None.

## Proof depends on

None.

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://www.numdam.org/item/ITA_2009__43_2_339_0.pdf), *RAIRO – Theoretical Informatics and Applications* **43** (2009), 339–364, p. 345, Definitions 3.1–3.2 and the paragraph following Definition 3.2.

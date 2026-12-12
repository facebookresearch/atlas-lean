# 1′-acceptance of infinite words by a Turing machine

Let $Q$ be a finite set of states, $q_0\in Q$ the initial state, $F\subseteq Q$ the designated states, and $\Sigma\subseteq\Gamma$ the finite input and tape alphabets. A nondeterministic Turing machine chooses a transition from $\delta(q,c)\subseteq Q\times\Gamma\times\{L,R,S\}$ when it reads $c$ in state $q$: it changes state, writes a symbol and moves left, moves right or stays put.

On an infinite word $w\in\Sigma^\omega$, a run is an infinite sequence of legal configurations starting with state $q_0$, tape $w$ and head at position $1$. It is *complete* if for every $n\geq1$ the head reaches a position at least $n$. It is *nonoscillating* if no tape position is visited infinitely often.

The machine **1′-accepts** $w$ if some complete, nonoscillating run on $w$ stays in $F$ at every step, including the initial configuration. Its language is the set of words it 1′-accepts. This is not the Büchi condition on a run: Büchi acceptance asks for infinitely many visits to $F$, not that every state belong to $F$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://doi.org/10.1051/ita/2009001), *RAIRO – Theoretical Informatics and Applications* 43 (2009), 339–364, Definitions 3.1–3.3, p. 345; [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1).

# One-prime acceptance of infinite words by Turing machines

Let $\mathcal M=(Q,\Sigma,\Gamma,\delta,q_0)$ be a nondeterministic Turing machine. The state set $Q$, input alphabet $\Sigma$ and tape alphabet $\Gamma\supseteq\Sigma$ are finite. The transition map $\delta$ assigns to a state and tape symbol a subset of $Q\times\Gamma\times\{L,R,S\}$: the new state, the written symbol, and the head movement (left, right or stay). The initial state is $q_0\in Q$. Fix $F\subseteq Q$.

A run on an infinite word $w\in\Sigma^\omega$ is an infinite sequence of configurations $(q_i,\alpha_i,j_i)_{i\geq1}$, with consecutive configurations related by a transition, starting in $(q_0,w,1)$. Here $\alpha_i$ is the tape word in $\Gamma^\omega$ and $j_i$ the head position. The run is complete if for each $n\geq1$ some $j_i\geq n$; it is nonoscillating if no position is visited infinitely often. The **$1'$-accepted language** $L(\mathcal M,F)$ consists of the words admitting a complete nonoscillating run with $q_i\in F$ for every $i\geq1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). Definitions 5.1–5.2 in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).

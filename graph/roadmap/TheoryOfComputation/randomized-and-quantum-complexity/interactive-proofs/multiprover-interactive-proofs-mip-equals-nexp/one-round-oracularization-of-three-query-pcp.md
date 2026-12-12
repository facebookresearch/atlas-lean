# One-round oracularization of a three-query PCP

Let $[N]=\{1,\ldots,N\}$, let $\Sigma$ be a finite alphabet, let

$$
R:[N]^3\times\Sigma^3\to\{0,1\},
$$

and let $\pi$ be a probability distribution on triples $(q_1,q_2,q_3)$ with $q_1<q_2<q_3$. A *nonadaptive three-query PCP game* $G=(N,\Sigma,R,\pi)$ asks its prover to commit to a string $\Pi\in\Sigma^N$ and accepts on a sampled triple exactly when

$$
R\bigl(q_1,q_2,q_3,\Pi[q_1],\Pi[q_2],\Pi[q_3]\bigr)=1.
$$

Its value is

$$
w(G)=\max_{\Pi\in\Sigma^N}
\Pr_{(q_1,q_2,q_3)\sim\pi}
\left[R\bigl(q_1,q_2,q_3,\Pi[q_1],\Pi[q_2],\Pi[q_3]\bigr)=1\right].
$$

Allowing the prover a randomized strategy does not change this value, because some deterministic string in its support attains at least the same acceptance probability.

The *one-round oracularization* of $G$ is the following two-prover game $G'$. The verifier samples $(q_1,q_2,q_3)$ according to $\pi$, chooses $j\in\{1,2,3\}$ uniformly, sends the full triple to the first prover and $q_j$ to the second prover, and receives $(a_1,a_2,a_3)\in\Sigma^3$ and $a\in\Sigma$. It accepts exactly when both

1. $R(q_1,q_2,q_3,a_1,a_2,a_3)=1$ (the simulation test), and
2. $a=a_j$ (the consistency test).

Thus the first prover supplies all answers needed to simulate the PCP verifier, while the second prover is asked for one randomly selected answer without learning the other two questions.

## Depends on

- [Two-prover one-round game and its value](../../../pcp-and-inapproximability/two-prover-games-and-parallel-repetition/two-prover-one-round-game.md)

## Sources

- T. Ito, H. Kobayashi, and K. Matsumoto, “Oracularization and Two-Prover One-Round Interactive Proofs against Nonlocal Strategies”, *Proceedings of the 24th Annual IEEE Conference on Computational Complexity*, pp. 217–228, 2009, Sections 2.2–2.3, [https://doi.org/10.1109/CCC.2009.22](https://doi.org/10.1109/CCC.2009.22).

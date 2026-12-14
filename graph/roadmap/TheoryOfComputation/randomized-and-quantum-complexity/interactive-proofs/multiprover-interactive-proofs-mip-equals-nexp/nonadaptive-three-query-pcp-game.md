# Nonadaptive three-query PCP game and its value

Let $Q$ be a positive integer, let $A$ be a finite alphabet, let

$$
R:[Q]^3\times A^3\to\{0,1\},
$$

and let $\pi$ be a probability distribution on triples $(q_1,q_2,q_3)$ with $1\le q_1<q_2<q_3\le Q$. A *nonadaptive three-query PCP game* $G=(Q,A,R,\pi)$ asks its prover to choose a string $\Pi\in A^Q$. The verifier samples $(q_1,q_2,q_3)$ according to $\pi$ and accepts exactly when

$$
R\bigl(q_1,q_2,q_3,\Pi[q_1],\Pi[q_2],\Pi[q_3]\bigr)=1.
$$

Its value is

$$
w(G)=\max_{\Pi\in A^Q}
\Pr_{(q_1,q_2,q_3)\sim\pi}
\left[R\bigl(q_1,q_2,q_3,\Pi[q_1],\Pi[q_2],\Pi[q_3]\bigr)=1\right].
$$

Allowing the prover a randomized strategy does not change the value.

## Depends on

- [Probabilistically checkable proofs](../../../complexity-classes/time-and-space-complexity-classes/pcp.md)

## Sources

- T. Ito, H. Kobayashi, and K. Matsumoto, “Oracularization and Two-Prover One-Round Interactive Proofs against Nonlocal Strategies”, *Proceedings of the 24th Annual IEEE Conference on Computational Complexity*, pp. 217–228, 2009, Section 2.2, [https://doi.org/10.1109/CCC.2009.22](https://doi.org/10.1109/CCC.2009.22).

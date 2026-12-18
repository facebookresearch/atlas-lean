# One-round oracularization of a three-query PCP

Let $G=(Q,A,R,\pi)$ be a nonadaptive three-query PCP game. Its *one-round oracularization* is the following two-prover game $G'$. The verifier samples $(q_1,q_2,q_3)$ according to $\pi$, chooses $j\in\{1,2,3\}$ uniformly, sends the full triple to the first prover and $q_j$ to the second prover, and receives $(a_1,a_2,a_3)\in A^3$ and $a\in A$. It accepts exactly when both

1. $R(q_1,q_2,q_3,a_1,a_2,a_3)=1$ (the simulation test), and
2. $a=a_j$ (the consistency test).

Thus the first prover supplies all answers needed to simulate the PCP verifier, while the second prover is asked for one randomly selected answer without learning the other two questions.

## Depends on

- [Nonadaptive three-query PCP game and its value](nonadaptive-three-query-pcp-game.md)
- [Two-prover one-round game and its value](../../../pcp-and-inapproximability/two-prover-games-and-parallel-repetition/two-prover-one-round-game.md)

## Sources

- T. Ito, H. Kobayashi, and K. Matsumoto, “Oracularization and Two-Prover One-Round Interactive Proofs against Nonlocal Strategies”, *Proceedings of the 24th Annual IEEE Conference on Computational Complexity*, pp. 217–228, 2009, Section 2.3, [https://doi.org/10.1109/CCC.2009.22](https://doi.org/10.1109/CCC.2009.22).

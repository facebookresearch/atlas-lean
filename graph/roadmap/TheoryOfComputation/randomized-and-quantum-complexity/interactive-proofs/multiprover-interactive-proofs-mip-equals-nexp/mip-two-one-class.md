# The class $\mathrm{MIP}(2,1)$

The class $\mathrm{MIP}(2,1)$ consists of the languages $L$ for which there are polynomial-time computable functions $c$ and $s$ with

$$
0\le s(n)<c(n)\le1
\qquad\text{and}\qquad
c(n)-s(n)\ge\frac1{\mathrm{poly}(n)},
$$

and a probabilistic polynomial-time verifier that sends one polynomial-length question to each of two non-communicating provers in a single round and receives one polynomial-length answer from each. If $x\in L$, some prover strategies make the verifier accept with probability at least $c(|x|)$; if $x\notin L$, every pair of prover strategies is accepted with probability at most $s(|x|)$.

## Depends on

- [Two-prover one-round game and its value](../../../pcp-and-inapproximability/two-prover-games-and-parallel-repetition/two-prover-one-round-game.md)

## Sources

- U. Feige and L. Lovász, “Two-prover one-round proof systems: their power and their problems”, *Proceedings of the 24th Annual ACM Symposium on Theory of Computing*, pp. 733–744, 1992, [https://doi.org/10.1145/129712.129783](https://doi.org/10.1145/129712.129783).
- T. Ito, H. Kobayashi, and K. Matsumoto, “Oracularization and Two-Prover One-Round Interactive Proofs against Nonlocal Strategies”, *Proceedings of the 24th Annual IEEE Conference on Computational Complexity*, pp. 217–228, 2009, Section 1.2, [https://doi.org/10.1109/CCC.2009.22](https://doi.org/10.1109/CCC.2009.22).

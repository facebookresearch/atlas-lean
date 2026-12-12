# Feige–Lovász theorem: $\mathrm{MIP}(2,1)=\mathrm{NEXP}$

For every constant $c\ge1$ and every language $L\in\mathrm{NEXP}$, there is a classical two-prover one-round interactive proof system with perfect completeness and soundness at most $2^{-n^c}$ on inputs of length $n$. Conversely, every language with a classical two-prover one-round interactive proof is in $\mathrm{NEXP}$. Therefore

$$
\mathrm{MIP}(2,1)=\mathrm{NEXP}.
$$

Equivalently, for every constant $c\ge1$, it is $\mathrm{NEXP}$-complete to distinguish succinctly described two-prover one-round games of value $1$ from those of value at most $2^{-n^c}$.

## Proof sketch

Start with the perfect-complete, constant-soundness two-prover one-round system obtained from three-query PCP oracularization. Write its soundness as $1-\delta$, where $\delta>0$ is a constant. Its answer sets have constant size, so the Raz–Holenstein parallel repetition bound gives

$$
\operatorname{val}(G^t)\le
\left(1-\frac{\delta^3}{6000}\right)^{t/\log_2(|A||B|)}.
$$

For fixed $c$, choosing $t=O(n^c)$ with a sufficiently large constant makes this at most $2^{-n^c}$. Parallel repetition preserves perfect completeness, and the repeated questions and answers still have polynomial length. The reverse inclusion follows from $\mathrm{MIP}\subseteq\mathrm{NEXP}$ by guessing the exponential-size prover strategy tables and evaluating the verifier on every random string. The same construction and simulation establish the succinct-game promise formulation.

## Depends on

- [Two-prover one-round game and its value](../../../pcp-and-inapproximability/two-prover-games-and-parallel-repetition/two-prover-one-round-game.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [Fortnow–Rompel–Sipser oracle characterization of $\mathrm{MIP}$](mip-equals-oracle-proof-systems.md)

## Proof depends on

- [Soundness of three-query PCP oracularization](soundness-of-three-query-pcp-oracularization.md)
- [Parallel repetition theorem (Raz, Holenstein)](../../../pcp-and-inapproximability/two-prover-games-and-parallel-repetition/parallel-repetition-theorem.md)
- [Upper bound $\mathrm{MIP}\subseteq\mathrm{NEXP}$](mip-contained-in-nexp.md)

## Sources

- U. Feige and L. Lovász, “Two-prover one-round proof systems: their power and their problems”, *Proceedings of the 24th Annual ACM Symposium on Theory of Computing*, pp. 733–744, 1992, Theorem 1, [https://doi.org/10.1145/129712.129783](https://doi.org/10.1145/129712.129783).
- T. Ito, H. Kobayashi, and K. Matsumoto, “Oracularization and Two-Prover One-Round Interactive Proofs against Nonlocal Strategies”, *Proceedings of the 24th Annual IEEE Conference on Computational Complexity*, pp. 217–228, 2009, Theorem 5 and Theorem 9(i), [https://doi.org/10.1109/CCC.2009.22](https://doi.org/10.1109/CCC.2009.22).
- R. Raz, “A Parallel Repetition Theorem”, *SIAM Journal on Computing* 27(3):763–803, 1998.
- T. Holenstein, “Parallel Repetition: Simplifications and the No-Signaling Case”, *Theory of Computing* 5:141–172, 2009.

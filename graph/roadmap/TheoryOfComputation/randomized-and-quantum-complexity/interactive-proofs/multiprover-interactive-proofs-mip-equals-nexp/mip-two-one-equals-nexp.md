# Feige–Lovász theorem: $\mathrm{MIP}(2,1)=\mathrm{NEXP}$

For every constant $k\ge1$ and every language $L\in\mathrm{NEXP}$, there is a two-prover one-round proof system of the form defining $\mathrm{MIP}(2,1)$, with perfect completeness and soundness at most $2^{-n^k}$ on inputs of length $n$. Conversely, every language in $\mathrm{MIP}(2,1)$ is in $\mathrm{NEXP}$. Therefore

$$
\mathrm{MIP}(2,1)=\mathrm{NEXP}.
$$

## Proof sketch

For an input $x$, let $G'_x$ be the perfect-complete, constant-soundness two-prover one-round game obtained from three-query PCP oracularization. There is a constant $\delta>0$ such that $\operatorname{val}(G'_x)=1$ when $x\in L$, while $\operatorname{val}(G'_x)\le1-\delta$ when $x\notin L$. Its answer sets are $A=\{0,1\}^3$ and $B=\{0,1\}$, so $\log_2(|A||B|)=4$. The Raz–Holenstein parallel repetition bound gives, for $x\notin L$,

$$
\operatorname{val}\bigl((G'_x)^t\bigr)\le
\left(1-\frac{\delta^3}{6000}\right)^{t/4}.
$$

For fixed $k$, choosing $t=\Theta(n^k)$ with a sufficiently large constant makes this at most $2^{-n^k}$. Parallel repetition preserves perfect completeness, and the repeated questions and answers still have polynomial length. The reverse inclusion uses the strategy-table argument from $\mathrm{MIP}\subseteq\mathrm{NEXP}$: guess the exponential-size prover strategy tables and evaluate the verifier on every random string. That enumeration uses only the inverse-polynomial completeness–soundness gap, not the particular constants $2/3$ and $1/3$.

## Depends on

- [The class $\mathrm{MIP}(2,1)$](mip-two-one-class.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

- [$\mathrm{NEXP}$ has perfect-complete constant-soundness two-prover one-round proofs](nexp-has-perfect-complete-constant-soundness-two-prover-one-round-proofs.md)
- [Parallel repetition of a two-prover game](../../../pcp-and-inapproximability/two-prover-games-and-parallel-repetition/parallel-repetition-of-a-game.md)
- [Parallel repetition theorem (Raz, Holenstein)](../../../pcp-and-inapproximability/two-prover-games-and-parallel-repetition/parallel-repetition-theorem.md)
- [Upper bound $\mathrm{MIP}\subseteq\mathrm{NEXP}$](mip-contained-in-nexp.md)

## Sources

- U. Feige and L. Lovász, “Two-prover one-round proof systems: their power and their problems”, *Proceedings of the 24th Annual ACM Symposium on Theory of Computing*, pp. 733–744, 1992, Theorem 1, [https://doi.org/10.1145/129712.129783](https://doi.org/10.1145/129712.129783).
- T. Ito, H. Kobayashi, and K. Matsumoto, “Oracularization and Two-Prover One-Round Interactive Proofs against Nonlocal Strategies”, *Proceedings of the 24th Annual IEEE Conference on Computational Complexity*, pp. 217–228, 2009, Theorem 5 and Theorem 9(i), [https://doi.org/10.1109/CCC.2009.22](https://doi.org/10.1109/CCC.2009.22).
- T. Holenstein, “Parallel Repetition: Simplifications and the No-Signaling Case”, *Theory of Computing* 5:141–172, 2009, Theorem 2.5.

# Feige–Lovász one-round two-prover characterization of $\mathrm{NEXP}$

Every language in $\mathrm{NEXP}$ admits a two-prover, one-round interactive proof system with perfect completeness and exponentially small soundness error $2^{-n^c}$, i.e. $\mathrm{MIP}(2, 1) = \mathrm{NEXP}$.

## Statement

For every constant $c \ge 1$ and every language $L \in \mathrm{NEXP}$, there exists a two-prover one-round interactive proof system $\mathrm{MIP}(2, 1)$ (a single simultaneous pair of polynomial-length questions $(q_1, q_2)$ sent to $P_1, P_2$ and polynomial-length answers $(a_1, a_2)$) with completeness $1$ and soundness error at most $2^{-n^c}$. Equivalently, deciding whether a succinctly described two-prover one-round game has value $1$ or at most $2^{-n^c}$ is $\mathrm{NEXP}$-complete.

## Expansion

Decompose the Feige–Lovász parallelization into three modules:

1. *Oracularization of sum-check*: compress the multi-round BFL sum-check protocol into a single round with two provers by asking $P_1$ for all round polynomials along a line/subspace and $P_2$ for a consistency check at a random point.
2. *Initial soundness gap in one round*: show the resulting one-round two-prover game has completeness $1$ and soundness at most $1 - 1/\mathrm{poly}(n)$.
3. *Parallel repetition*: amplify soundness from $1 - 1/\mathrm{poly}(n)$ to $2^{-n^c}$ via parallel repetition (using Feige–Lovász's matrix-norm relaxation or Raz's parallel repetition theorem).

## Depends on

- [Babai–Fortnow–Lund theorem: $\mathrm{MIP} = \mathrm{NEXP}$](bfl-mip-equals-nexp.md)
- [Parallel repetition theorem (Raz, Holenstein)](../../../../computational-complexity/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/parallel-repetition-theorem.md)

## Proof depends on

- [Babai–Fortnow–Lund theorem: $\mathrm{MIP} = \mathrm{NEXP}$](bfl-mip-equals-nexp.md)
- [Parallel repetition theorem (Raz, Holenstein)](../../../../computational-complexity/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/parallel-repetition-theorem.md)

## Sources

- U. Feige and L. Lovász, "Two-prover one-round proof systems: their power and their problems", *Proceedings of the 24th Annual ACM Symposium on Theory of Computing (STOC)*, pp. 733–744, 1992, Theorem 1, [https://doi.org/10.1145/129712.129783](https://doi.org/10.1145/129712.129783).

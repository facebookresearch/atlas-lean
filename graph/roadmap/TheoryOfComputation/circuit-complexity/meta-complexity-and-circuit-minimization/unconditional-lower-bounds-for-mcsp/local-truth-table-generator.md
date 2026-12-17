# Local truth-table generator

Let $n\ge 1$ and $\ell\ge 0$ be integers, and read each output of $G:\{0,1\}^{\ell}\to\{0,1\}^{2^n}$ as a truth table indexed by $\{0,1\}^n$ in lexicographic order. The map $G$ is local if, for every seed $z\in\{0,1\}^{\ell}$, the Boolean function with truth table $G(z)$ can be computed using at most $\ell$ gates over the bounded-fan-in basis $\{\land,\lor,\lnot\}$, with unrestricted fan-out.

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)

## Proof depends on

None.

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, and Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", STACS (2021), doi:10.4230/LIPIcs.STACS.2021.23, Section 2.6, opening definition, p. 23:11; circuit-size convention in Section 2.1, p. 23:8.

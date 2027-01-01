# Local truth-table generator

Let $n$ and $m$ be positive integers. A map $G\colon\{0,1\}^m\to\{0,1\}^{2^n}$ is local if, for every seed $z\in\{0,1\}^m$, the string $G(z)$ is a yes-instance of $\mathrm{MCSP}$ at circuit-size threshold $m$. Here the string lists the function values in lexicographic order of the $n$-bit inputs. Circuit size counts binary AND gates, binary OR gates, and unary NOT gates, with unrestricted fan-out.

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)

## Proof depends on

None.

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, and Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", STACS (2021), doi:10.4230/LIPIcs.STACS.2021.23, Section 2.6, p. 23:11; circuit-size convention in Section 2.1, p. 23:8.

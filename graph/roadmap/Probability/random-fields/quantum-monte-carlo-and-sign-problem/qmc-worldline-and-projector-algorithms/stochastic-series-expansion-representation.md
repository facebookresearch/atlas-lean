# Stochastic series expansion (SSE) representation

Sandvik's stochastic series expansion writes $Z(\beta) = \operatorname{Tr}(e^{-\beta H})$ directly as a Taylor series in $\beta$ over finite sequences of diagonal and off-diagonal bond operators, yielding a discrete, zero-Trotter-error configuration space.

Let $H = -\sum_{b=1}^{N_b} \bigl(H_{1, b} + H_{2, b}\bigr)$ be a Hermitian Hamiltonian on a finite-dimensional Hilbert space $\mathcal{H}$ with orthonormal basis $\{|\alpha\rangle : \alpha \in \Omega\}$, decomposed into diagonal bond operators $H_{1, b}$ (shifted by a constant so that $\langle \alpha | H_{1, b} | \alpha \rangle \ge 0$ for all $\alpha, b$) and off-diagonal bond operators $H_{2, b}$ (with $\langle \alpha | H_{2, b} | \alpha \rangle = 0$). Then for every $\beta > 0$, the exact partition function is

$$
Z(\beta) = \sum_{n=0}^{\infty} \frac{\beta^n}{n!} \sum_{\alpha \in \Omega} \sum_{S_n} \left\langle \alpha \middle| \prod_{p=1}^{n} H_{a_p, b_p} \middle| \alpha \right\rangle,
$$

where $S_n = ((a_1, b_1), \dots, (a_n, b_n)) \in (\{1, 2\} \times \{1, \dots, N_b\})^n$ runs over all operator strings of length $n$. Introducing a cutoff $L \ge n$ by inserting $L - n$ identity operators $H_{0, 0} = I$ gives the equivalent fixed-length representation with combinatorial weight $\frac{\beta^n (L - n)!}{L!}$ for every valid configuration $(\alpha, S_L)$ (choosing $L$ larger than the maximum expansion order $n$ reached in the simulation, Sandvik 1999, §II). The exact internal energy satisfies $\langle H \rangle_\beta = -\langle n \rangle / \beta$ (up to the constant diagonal shift).

## Depends on

- [Finite-dimensional quantum partition function and thermal expectations](quantum-partition-function-and-thermal-expectations.md)
- [Continuous-time worldline Dyson expansion](continuous-time-worldline-dyson-expansion.md)

## Proof depends on

- [Finite-dimensional quantum partition function and thermal expectations](quantum-partition-function-and-thermal-expectations.md)

## Sources

- A. W. Sandvik and J. Kurkijärvi, *Quantum Monte Carlo simulation method for spin systems*, Physical Review B 43(7) (1991), 5950–5961, §II, [DOI:10.1103/PhysRevB.43.5950](https://doi.org/10.1103/PhysRevB.43.5950).
- A. W. Sandvik, *Stochastic series expansion method with operator-loop update*, Physical Review B 59(22) (1999), R14157–R14160, §II, [DOI:10.1103/PhysRevB.59.R14157](https://doi.org/10.1103/PhysRevB.59.R14157).

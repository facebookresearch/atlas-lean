# Quantum Gibbs-state clustering of correlations and Markov property

Above a universal critical temperature $\beta < \beta^*$ on any finite-growth interaction hypergraph, quantum Gibbs states exhibit exponential decay of generalized covariances, while one-dimensional finite-range quantum Gibbs states satisfy sub-exponential decay of conditional mutual information at every positive temperature.

Let $H = \sum_{\lambda \in E} h_\lambda$ be a local Hamiltonian on a finite interaction hypergraph $(V, E)$ with growth constant $\alpha$ and local interaction strength $J := \max_{\lambda \in E} \|h_\lambda\|_\infty$, and let $g(\beta) = e^{-\beta H} / \operatorname{Tr}(e^{-\beta H})$ be its Gibbs state at inverse temperature $\beta$.

1. (High-temperature exponential clustering, Kliesch, Gogolin, Kastoryano, Riera, and Eisert 2014, Theorem 2, Eqs. (9)–(11)) Define $\beta^* := \frac{1}{2J} \ln\!\bigl(\frac{1 + \sqrt{1 + 4/\alpha}}{2}\bigr)$ and $\xi(\beta) := \bigl|\ln\!\bigl(\alpha e^{2|\beta| J}(e^{2|\beta| J} - 1)\bigr)\bigr|^{-1}$. For every $|\beta| < \beta^*$, every $\tau \in [0, 1]$, and every pair of operators $A, B$ with $a := \min\{|\partial A|, |\partial B|\}$ and graph distance $\mathrm{d}(A, B) \ge L_0(\beta, a)$, the generalized covariance $\operatorname{cov}_{g(\beta)}^{\tau}(A, B) := \operatorname{Tr}\bigl(g(\beta)^\tau A g(\beta)^{1 - \tau} B\bigr) - \operatorname{Tr}(g(\beta) A) \operatorname{Tr}(g(\beta) B)$ (which at $\tau = 0$ equals $\operatorname{Tr}(g(\beta) B A) - \operatorname{Tr}(g(\beta) A)\operatorname{Tr}(g(\beta) B)$, agreeing with $\operatorname{Tr}(g(\beta) A B) - \operatorname{Tr}(g(\beta) A)\operatorname{Tr}(g(\beta) B)$ whenever $A$ and $B$ have disjoint supports and hence commute) satisfies

$$
\bigl|\operatorname{cov}_{g(\beta)}^{\tau}(A, B)\bigr| \le \frac{4 a \, \|A\|_\infty \|B\|_\infty}{\ln(3) \bigl(1 - e^{-1/\xi(\beta)}\bigr)} \, e^{-\mathrm{d}(A, B) / \xi(\beta)}.
$$

2. (1D quantum approximate Markov property at all temperatures, Kato and Brandão 2019, Theorem 4 and Corollary 5) For a finite-range Hamiltonian on a one-dimensional spin chain split into contiguous intervals $A, B, C$ with $B$ separating $A$ from $C$, at every inverse temperature $\beta > 0$ the conditional mutual information $I(A : C \mid B)_{g(\beta)} := S(AB) + S(BC) - S(B) - S(ABC)$ decays sub-exponentially in $|B|$: $I(A : C \mid B)_{g(\beta)} \le c \exp(-c' |B|^{1/2})$ (for constants $c, c' > 0$ depending on $\beta$ and interaction parameters).

## Depends on

- [Finite-range and exponentially decaying quantum lattice spin systems](../../../../QuantumInformation/quantum-states-distances-and-entropy/lieb-robinson-bounds-and-area-laws/finite-range-quantum-lattice-spin-system.md)
- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)

## Proof depends on

- [Finite-range and exponentially decaying quantum lattice spin systems](../../../../QuantumInformation/quantum-states-distances-and-entropy/lieb-robinson-bounds-and-area-laws/finite-range-quantum-lattice-spin-system.md)
- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)

## Sources

- M. Kliesch, C. Gogolin, M. J. Kastoryano, A. Riera, and J. Eisert, *Locality of temperature*, Physical Review X 4(3) (2014), 031019, Theorem 2 (Eqs. (9)–(11)), [DOI:10.1103/PhysRevX.4.031019](https://doi.org/10.1103/PhysRevX.4.031019), [arXiv:1309.0816](https://arxiv.org/abs/1309.0816).
- K. Kato and F. G. S. L. Brandão, *Quantum approximate Markov chains are thermal*, Communications in Mathematical Physics 370(1) (2019), 117–149, Theorem 4 and Corollary 5, [DOI:10.1007/s00220-019-03485-6](https://doi.org/10.1007/s00220-019-03485-6), [arXiv:1609.06636](https://arxiv.org/abs/1609.06636).

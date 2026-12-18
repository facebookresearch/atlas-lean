# Wootters: closed formula for the entanglement of formation of two qubits

Wootters found an explicit formula for the entanglement of formation of an arbitrary two-qubit mixed state as a monotone function of its concurrence, computed from the eigenvalues of the state multiplied by its spin-flipped version.

**Theorem (Wootters, 1998).** Let $\rho$ be a density operator on $\mathbb{C}^2 \otimes \mathbb{C}^2$, let $\tilde\rho = (\sigma_y \otimes \sigma_y)\, \bar\rho \, (\sigma_y \otimes \sigma_y)$, where $\bar\rho$ is the complex conjugate in the computational basis, and let $\lambda_1 \ge \lambda_2 \ge \lambda_3 \ge \lambda_4 \ge 0$ be the square roots of the eigenvalues of $\rho\tilde\rho$. Define the concurrence $C(\rho) = \max\{0, \lambda_1 - \lambda_2 - \lambda_3 - \lambda_4\}$. The eigenvalues of $\rho\tilde\rho$ are real and nonnegative, so the $\lambda_i$ are well defined. Let $S(\sigma) = -\mathrm{tr}(\sigma \log_2 \sigma)$ be the von Neumann entropy in bits, with $0 \log_2 0 = 0$. Then the entanglement of formation $E_F(\rho) = \min \sum_i p_i \, S(\mathrm{tr}_B |\psi_i\rangle\langle\psi_i|)$, the minimum over finite decompositions $\rho = \sum_i p_i |\psi_i\rangle\langle\psi_i|$ into unit vectors with $p_i > 0$, equals

$$
E_F(\rho) = h\Bigl(\frac{1 + \sqrt{1 - C(\rho)^2}}{2}\Bigr),
$$

where $h(x) = -x\log_2 x - (1-x)\log_2(1-x)$ is the binary entropy in bits, with the same convention $0 \log_2 0 = 0$, so $h(1) = 0$ and $E_F(\rho) = 0$ exactly when $C(\rho) = 0$.

## Expansion

For a pure state, $E_F$ is a convex increasing function $\mathcal{E}(C)$ of the pure-state concurrence $C(\psi) = |\langle \psi | \tilde\psi\rangle|$. Wootters constructs, from the subnormalized eigenvectors of $\rho\tilde\rho$, a decomposition of $\rho$ into at most four pure states, all with concurrence $C(\rho)$. When $\rho$ has rank less than $4$ there are fewer than four nonzero eigenvectors, and the construction uses only the nonzero weights. He shows that no decomposition has smaller average concurrence, and uses convexity and monotonicity of $\mathcal{E}$ to conclude that this decomposition minimizes the average entanglement.

Key unstated prerequisites needed before this node is ready for formalization:

- Entanglement of formation and pure-state decompositions of mixed states (Hughston–Jozsa–Wootters).
- The spin-flip operation and the concurrence of pure two-qubit states.
- Convexity of $C \mapsto h\bigl((1 + \sqrt{1 - C^2})/2\bigr)$ on $[0, 1]$.

## Depends on

- [Entanglement cost equals regularized entanglement of formation](entanglement-cost-equals-regularized-entanglement-of-formation.md)
- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)

## Proof depends on

- [Entanglement cost equals regularized entanglement of formation](entanglement-cost-equals-regularized-entanglement-of-formation.md)
- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)

## Sources

- W. K. Wootters, “Entanglement of Formation of an Arbitrary State of Two Qubits”, *Physical Review Letters* 80(10) (1998), 2245–2248, [doi:10.1103/physrevlett.80.2245](https://doi.org/10.1103/physrevlett.80.2245) (the closed formula for the entanglement of formation in terms of the concurrence, the main result of the letter, with the optimal decomposition constructed from the eigenvectors of $\rho\tilde\rho$).

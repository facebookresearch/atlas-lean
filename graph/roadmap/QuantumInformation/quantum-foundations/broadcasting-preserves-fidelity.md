# Broadcasting preserves fidelity

Let $H$ be a nonzero finite-dimensional complex Hilbert space, let $\rho_0,\rho_1$ be density operators on $H$, and let $\Phi$ be a quantum channel from operators on $H$ to operators on $H\otimes H$. Write $\tau_s=\Phi(\rho_s)$ for $s\in\{0,1\}$. If tracing out either tensor factor of $\tau_s$ gives $\rho_s$ for each $s\in\{0,1\}$, then $F(\tau_0,\tau_1)=F(\rho_0,\rho_1)$, where $F(\alpha,\beta)=\operatorname{tr}\bigl((\alpha^{1/2}\beta\alpha^{1/2})^{1/2}\bigr)$ for density operators on the same space and square roots denote positive semidefinite square roots.

## Depends on

- [Quantum channel](../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

- [Monotonicity of fidelity under channels](../quantum-operations/monotonicity-of-fidelity-under-channels.md)

## Sources

- H. Barnum, C. M. Caves, C. A. Fuchs, R. Jozsa and B. Schumacher, "Noncommuting mixed states cannot be broadcast", Physical Review Letters 76 (1996), arXiv:quant-ph/9511010v1, p. 4, Eq. (4), and pp. 6–7, Eqs. (12)–(17).

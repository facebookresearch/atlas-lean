# The GHZ state saturates the Heisenberg limit

The $N$-probe GHZ state $\frac{1}{\sqrt{2}}(|\lambda_{\max}\rangle^{\otimes N} + |\lambda_{\min}\rangle^{\otimes N})$ has quantum Fisher information $N^2(\Delta h)^2$, the Heisenberg value, and a parity measurement attains it.

Let $h$ be a non-scalar Hermitian operator on a finite-dimensional Hilbert space $\mathcal{H}$ ($\dim \mathcal{H} \ge 2$) with spectral width $\Delta h = \lambda_{\max} - \lambda_{\min} > 0$, let $H_N = \sum_{k=1}^{N} h^{(k)}$ on $\mathcal{H}^{\otimes N}$ ($N \ge 1$), and allow an arbitrary finite-dimensional ancilla space $\mathcal{H}_A$ untouched by the encoding ($U_\theta^{\otimes N} \otimes I_A$).

The maximally entangled $N$-probe *GHZ state*

$$
|\mathrm{GHZ}_N\rangle = \frac{1}{\sqrt{2}}\bigl(|\lambda_{\max}\rangle^{\otimes N} + |\lambda_{\min}\rangle^{\otimes N}\bigr)
$$

evolves to $\frac{1}{\sqrt{2}}(e^{-i N \lambda_{\max} \theta}|\lambda_{\max}\rangle^{\otimes N} + e^{-i N \lambda_{\min} \theta}|\lambda_{\min}\rangle^{\otimes N})$, achieves exact variance $\operatorname{Var}_{|\mathrm{GHZ}_N\rangle}(H_N) = \frac{1}{4} N^2 (\Delta h)^2$, hence $F_Q = N^2 (\Delta h)^2$, and attains $F_{\mathrm{cl}} = N^2(\Delta h)^2$ at any $\theta$ with $\sin(N\Delta h\,\theta) \neq 0$ by measuring the two-outcome projector onto $|\mathrm{GHZ}_N^\pm\rangle = \frac{1}{\sqrt{2}}(|\lambda_{\max}\rangle^{\otimes N} \pm |\lambda_{\min}\rangle^{\otimes N})$ (which can be implemented by local measurements in the $\{|\lambda_{\max}\rangle \pm |\lambda_{\min}\rangle\}$ basis on the two-dimensional code subspace $\operatorname{span}\{|\lambda_{\max}\rangle, |\lambda_{\min}\rangle\}^{\otimes N}$ followed by classical parity).

## Proof sketch

The GHZ state is an equal superposition of eigenvectors of $H_N$ with eigenvalues $N\lambda_{\max}$ and $N\lambda_{\min}$, so $\operatorname{Var}_{|\mathrm{GHZ}_N\rangle}(H_N) = \frac{1}{4}N^2(\Delta h)^2$ and $F_Q = 4\operatorname{Var} = N^2(\Delta h)^2$. In the measurement basis $|\mathrm{GHZ}_N^\pm\rangle$ the outcome probabilities are $\frac{1}{2}(1 \pm \cos(N\Delta h\,\theta))$, whose classical Fisher information is $N^2(\Delta h)^2$ wherever $\sin(N\Delta h\,\theta) \ne 0$.

## Depends on

- [Heisenberg limit for unitary phase estimation](heisenberg-limit-and-ghz-saturation.md)

## Proof depends on

- [Quantum Fisher information of a pure unitary family](quantum-fisher-information-of-a-pure-unitary-family.md)

## Sources

- V. Giovannetti, S. Lloyd and L. Maccone, *Quantum metrology*, Phys. Rev. Lett. 96 (2006), 010401, equations (7)–(16). <https://doi.org/10.1103/PhysRevLett.96.010401>
- V. Giovannetti, S. Lloyd and L. Maccone, *Advances in quantum metrology*, Nature Photonics 5 (2011), 222–229, Section 2. <https://doi.org/10.1038/nphoton.2011.35>

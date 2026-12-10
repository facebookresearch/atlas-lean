# Standard quantum limit (SQL) for separable probe states

Under parallel unitary encoding $e^{-i\theta \sum_{k=1}^N h_k}$ with local spectral width $\Delta h = \lambda_{\max}(h) - \lambda_{\min}(h) > 0$, every separable $N$-probe state satisfies $F_Q(\rho_{\mathrm{sep}, \theta}) \le N(\Delta h)^2$, enforcing the standard quantum limit $\Delta\theta \ge \frac{1}{\sqrt{N}\,\Delta h}$.

Let $h$ be a Hermitian operator on a finite-dimensional single-probe Hilbert space $\mathcal{H}$ ($\dim \mathcal{H} \ge 2$) with extreme eigenvalues $\lambda_{\max} > \lambda_{\min}$ ($\Delta h = \lambda_{\max} - \lambda_{\min} > 0$), and let $H_N = \sum_{k=1}^{N} I^{\otimes(k-1)} \otimes h \otimes I^{\otimes(N-k)}$ generate the parallel unitary encoding $U_\theta^{\otimes N} = e^{-i\theta H_N}$ on $\mathcal{H}^{\otimes N}$ ($N \ge 1$). A state $\rho_{\mathrm{sep}}$ on $\mathcal{H}^{\otimes N}$ is *fully separable* if it is a finite convex combination $\rho_{\mathrm{sep}} = \sum_x p_x \rho_1^{(x)} \otimes \cdots \otimes \rho_N^{(x)}$ of product states.

For every fully separable $N$-probe state $\rho_{\mathrm{sep}}$ on $\mathcal{H}^{\otimes N}$,

$$
F_Q\bigl(U_\theta^{\otimes N} \rho_{\mathrm{sep}} (U_\theta^\dagger)^{\otimes N}\bigr) \le N\,(\Delta h)^2,
$$

and therefore every locally unbiased estimator (even using collective final measurements on the output state) satisfies the *standard quantum limit (SQL)*

$$
\Delta\theta = \sqrt{\operatorname{Var}_\theta(\hat{\theta})} \ge \frac{1}{\sqrt{N}\,\Delta h}.
$$

Consequently, violating $F_Q(\rho_\theta) \le N (\Delta h)^2$ witnesses entanglement in the probe state $\rho$.

## Proof sketch

For a fully separable state $\rho_{\mathrm{sep}} = \sum_x p_x \bigotimes_{k=1}^N \rho_k^{(x)}$, convexity and additivity of quantum Fisher information give $F_Q(U_\theta^{\otimes N} \rho_{\mathrm{sep}} (U_\theta^\dagger)^{\otimes N}) \le \sum_x p_x \sum_{k=1}^N F_Q(U_\theta \rho_k^{(x)} U_\theta^\dagger)$, and each term is at most $(\Delta h)^2$ by the single-probe maximum. Applying the single-parameter quantum Cramér–Rao bound yields $\Delta\theta \ge 1/(\sqrt{N}\Delta h)$.

## Depends on

- [Single-parameter quantum Cramér–Rao bound](single-parameter-quantum-cramer-rao-bound.md)
- [Additivity of quantum Fisher information on tensor products](convexity-and-additivity-of-quantum-fisher-information.md)
- [Convexity of quantum Fisher information](convexity-of-quantum-fisher-information.md)

## Proof depends on

- [Single-parameter quantum Cramér–Rao bound](single-parameter-quantum-cramer-rao-bound.md)
- [Additivity of quantum Fisher information on tensor products](convexity-and-additivity-of-quantum-fisher-information.md)
- [Convexity of quantum Fisher information](convexity-of-quantum-fisher-information.md)
- [Maximum quantum Fisher information of a single probe](maximum-quantum-fisher-information-of-a-single-probe.md)

## Sources

- V. Giovannetti, S. Lloyd and L. Maccone, *Quantum metrology*, Phys. Rev. Lett. 96 (2006), 010401, equations (1)–(6). <https://doi.org/10.1103/PhysRevLett.96.010401>
- V. Giovannetti, S. Lloyd and L. Maccone, *Advances in quantum metrology*, Nature Photonics 5 (2011), 222–229, Section 2. <https://doi.org/10.1038/nphoton.2011.35>

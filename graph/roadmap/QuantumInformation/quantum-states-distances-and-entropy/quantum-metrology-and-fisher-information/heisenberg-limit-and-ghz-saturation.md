# Heisenberg limit for unitary phase estimation

Under $N$-probe unitary encoding $e^{-i\theta \sum_{k=1}^N h_k}$, every probe state, entangled or ancilla-assisted, satisfies $F_Q(\rho_\theta) \le N^2(\Delta h)^2$, giving the Heisenberg limit $\Delta\theta \ge \frac{1}{N\,\Delta h}$.

Let $h$ be a non-scalar Hermitian operator on a finite-dimensional Hilbert space $\mathcal{H}$ ($\dim \mathcal{H} \ge 2$) with spectral width $\Delta h = \lambda_{\max} - \lambda_{\min} > 0$, let $H_N = \sum_{k=1}^{N} h^{(k)}$ on $\mathcal{H}^{\otimes N}$ ($N \ge 1$), and allow an arbitrary finite-dimensional ancilla space $\mathcal{H}_A$ untouched by the encoding ($U_\theta^{\otimes N} \otimes I_A$).

(Giovannetti–Lloyd–Maccone 2006) Since $\lambda_{\max}(H_N \otimes I_A) - \lambda_{\min}(H_N \otimes I_A) = N\,\Delta h$, every (possibly entangled, ancilla-assisted, mixed) probe state $\rho$ on $\mathcal{H}^{\otimes N} \otimes \mathcal{H}_A$ satisfies

$$
F_Q\bigl((U_\theta^{\otimes N} \otimes I_A)\,\rho\,((U_\theta^\dagger)^{\otimes N} \otimes I_A)\bigr) \le N^2\,(\Delta h)^2,
$$

and therefore every locally unbiased estimator obeys the *Heisenberg limit*

$$
\Delta\theta \ge \frac{1}{N\,\Delta h},
$$

a quadratic $\sqrt{N}$ enhancement over the standard quantum limit $1/(\sqrt{N}\,\Delta h)$. The identical bound $F_Q \le N^2(\Delta h)^2$ also holds for arbitrary adaptive sequential circuits making $N$ uses of $U_\theta$ interleaved with $\theta$-independent unitaries.

## Proof sketch

Convexity of QFI reduces the maximum over mixed states to pure states $|\Psi\rangle \in \mathcal{H}^{\otimes N} \otimes \mathcal{H}_A$, where $F_Q = 4\operatorname{Var}_{|\Psi\rangle}(H_N \otimes I_A)$. Since the extreme eigenvalues of $H_N \otimes I_A$ are $N \lambda_{\max}$ and $N \lambda_{\min}$, Popoviciu's inequality gives $4\operatorname{Var}(H_N \otimes I_A) \le N^2 (\Delta h)^2$. For adaptive sequential circuits $W_\theta = V_N U_\theta \cdots V_1 U_\theta$, shifting the generator by a global phase to $\tilde{h} = h - \frac{\lambda_{\max} + \lambda_{\min}}{2} I$ preserves the output density matrix while giving $\|\tilde{h}\| = \Delta h / 2$; differentiating $W_\theta|\psi\rangle$ and applying the triangle inequality gives $\||\partial_\theta W_\theta|\psi\rangle\| \le N \|\tilde{h}\| = N\Delta h / 2$, whence $F_Q \le 4\||\partial_\theta W_\theta|\psi\rangle\|^2 \le N^2 (\Delta h)^2$.

## Depends on

- [Single-parameter quantum Cramér–Rao bound](single-parameter-quantum-cramer-rao-bound.md)
- [Standard quantum limit (SQL) for separable probe states](standard-quantum-limit-for-separable-probes.md)

## Proof depends on

- [Convexity of quantum Fisher information](convexity-of-quantum-fisher-information.md)
- [Quantum Fisher information of a pure unitary family](quantum-fisher-information-of-a-pure-unitary-family.md)

## Sources

- V. Giovannetti, S. Lloyd and L. Maccone, *Quantum metrology*, Phys. Rev. Lett. 96 (2006), 010401, equations (7)–(16). <https://doi.org/10.1103/PhysRevLett.96.010401>
- V. Giovannetti, S. Lloyd and L. Maccone, *Advances in quantum metrology*, Nature Photonics 5 (2011), 222–229, Section 2. <https://doi.org/10.1038/nphoton.2011.35>

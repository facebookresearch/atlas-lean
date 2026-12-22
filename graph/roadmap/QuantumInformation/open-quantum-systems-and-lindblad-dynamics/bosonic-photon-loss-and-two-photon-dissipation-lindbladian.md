# Bosonic single-photon loss and two-photon dissipation Lindbladian

On a single bosonic mode $\mathcal{H} = \ell^2(\mathbb{N})$ with ladder operators $a, a^\dagger$, the driven-dissipative cat master equation combines two-photon stabilization $\kappa_2 \mathcal{D}[a^2 - \alpha^2]$ with single-photon loss $\kappa_1(1 + n_{\mathrm{th}})\mathcal{D}[a]$, thermal gain $\kappa_1 n_{\mathrm{th}} \mathcal{D}[a^\dagger]$, and dephasing $\kappa_\phi \mathcal{D}[\hat{n}]$.

Let $\mathcal{H} = \ell^2(\mathbb{N})$ be a single bosonic mode with Fock basis $\{|n\rangle\}_{n \ge 0}$, annihilation and creation operators $a, a^\dagger$ obeying $[a, a^\dagger] = I$ on the core of finite Fock superpositions, photon-number operator $\hat{n} = a^\dagger a$, and photon-number parity operator $\Pi = e^{i\pi \hat{n}} = (-1)^{\hat{n}}$.

**(1) Two-photon driven-dissipative Lindbladian.** (Mirrahimi et al. 2014, Section 2; Azouit–Sarlette–Rouchon 2016, Section 2 and Theorem 1.) For two-photon dissipation rate $\kappa_2 > 0$ and complex drive amplitude $\alpha \in \mathbb{C}$, the *two-photon stabilization generator* is

$$
\mathcal{L}_2(\rho) = \kappa_2 \mathcal{D}[a^2 - \alpha^2](\rho) = \kappa_2\left((a^2 - \alpha^2)\rho(a^{\dagger 2} - \alpha^{*2}) - \frac{1}{2}\{(a^{\dagger 2} - \alpha^{*2})(a^2 - \alpha^2),\, \rho\}\right),
$$

with jump operator $L_2 = \sqrt{\kappa_2}(a^2 - \alpha^2)$. Because $a^2$ shifts photon number by $-2$, the jump operator commutes with photon-number parity: $[L_2, \Pi] = 0$. For real $\alpha > 0$, Azouit, Sarlette, and Rouchon (2016, Theorem 1, proved for general $k$-photon dissipation $L = a^k - \alpha^k$) establish well-posedness of the Cauchy problem $\dot{\rho} = \mathcal{L}_2(\rho)$ on the generator domain $\mathcal{D}(\mathcal{A})$ inside the weighted trace-class Banach space $\mathcal{K}_L(\mathcal{H}) = \{\rho = \rho^\dagger \in \mathcal{T}_1(\mathcal{H}) : \operatorname{Tr}|(I + L^\dagger L)^{1/2}\rho(I + L^\dagger L)^{1/2}| < \infty\}$, showing that every initial operator $\rho_0 \in \mathcal{D}(\mathcal{A})$ yields a unique $C^1$ solution remaining in $\mathcal{D}(\mathcal{A})$ for all $t \ge 0$ and preserving positivity and trace.

**(2) Single-photon thermal loss-gain and dephasing Lindbladian.** (Guillaud–Mirrahimi 2019, Section VI.) For single-photon loss rate $\kappa_1 \ge 0$, mean thermal photon number $n_{\mathrm{th}} \ge 0$, and pure dephasing rate $\kappa_\phi \ge 0$, the *physical bosonic noise generator* is

$$
\mathcal{L}_{\mathrm{noise}}(\rho) = \kappa_1 (1 + n_{\mathrm{th}}) \mathcal{D}[a](\rho) + \kappa_1 n_{\mathrm{th}} \mathcal{D}[a^\dagger](\rho) + \kappa_\phi \mathcal{D}[\hat{n}](\rho).
$$

At zero temperature ($n_{\mathrm{th}} = 0$, $\kappa_\phi = 0$), $\mathcal{L}_{\mathrm{noise}}$ reduces to pure single-photon loss $\mathcal{L}_1(\rho) = \kappa_1 \mathcal{D}[a](\rho)$.

## Depends on

- [Quantum dynamical semigroup](quantum-dynamical-semigroup.md)
- [Weyl displacement operators and phase-space commutation relations](../quantum-error-correction/bosonic-codes/weyl-displacement-operators-and-phase-space-commutation.md)
- [Occupation-number ladder relations](../../Physics/quantum-field-theory/free-scalar-field/occupation-ladder-relations.md)
- [Trace-class operators on an arbitrary Hilbert space](../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md)

## Proof depends on

- [Quantum dynamical semigroup](quantum-dynamical-semigroup.md)
- [Weyl displacement operators and phase-space commutation relations](../quantum-error-correction/bosonic-codes/weyl-displacement-operators-and-phase-space-commutation.md)
- [Trace-class operators on an arbitrary Hilbert space](../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md)

## Sources

- R. Azouit, A. Sarlette and P. Rouchon, *Well-posedness and convergence of the Lindblad master equation for a quantum harmonic oscillator with multi-photon drive and damping*, ESAIM: COCV 22 (2016), 1353–1369 (`arXiv:1511.03898`), Section 2 and Theorem 1. [https://doi.org/10.1051/cocv/2016050](https://doi.org/10.1051/cocv/2016050), [https://arxiv.org/abs/1511.03898](https://arxiv.org/abs/1511.03898)
- M. Mirrahimi et al., *Dynamically protected cat-qubits: a new paradigm for universal quantum computation*, New J. Phys. 16 (2014), 045014, Section 2. [https://doi.org/10.1088/1367-2630/16/4/045014](https://doi.org/10.1088/1367-2630/16/4/045014)
- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section VI. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)

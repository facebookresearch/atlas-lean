# Exact two-dimensional dark code space of two-photon dissipation

For every $\alpha \in \mathbb{C} \setminus \{0\}$ and $\kappa_2 > 0$, the two-photon jump operator $L_2 = \sqrt{\kappa_2}(a^2 - \alpha^2)$ has exact two-dimensional kernel $\mathcal{C}_\alpha = \operatorname{span}\{|\alpha\rangle, |-\alpha\rangle\} = \operatorname{span}\{|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle\}$, so every state supported on $\mathcal{C}_\alpha$ is an exact dark steady state.

Let $\mathcal{H} = \ell^2(\mathbb{N})$ be a single bosonic mode with annihilation operator $a$, let $\alpha \in \mathbb{C} \setminus \{0\}$, and let $L_2 = \sqrt{\kappa_2}(a^2 - \alpha^2)$ ($\kappa_2 > 0$) be the two-photon stabilization jump operator on the natural domain $\mathcal{D}(a^2) = \{\sum_{n=0}^\infty c_n |n\rangle : \sum_{n=0}^\infty n(n-1)|c_n|^2 < \infty\}$.

**(Theorem, Mirrahimi et al. 2014, Section 2; Azouit–Sarlette–Rouchon 2016, Section 4, Theorem 2.)**

**(1) Exact kernel characterization.** A vector $|\psi\rangle \in \mathcal{D}(a^2)$ satisfies $L_2 |\psi\rangle = 0$ if and only if $|\psi\rangle \in \mathcal{C}_\alpha := \operatorname{span}\{|\alpha\rangle, |-\alpha\rangle\} = \operatorname{span}\{|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle\}$, where the orthonormal even and odd cat states are

$$
|\mathcal{C}_\alpha^{\pm}\rangle = \frac{|\alpha\rangle \pm |-\alpha\rangle}{\sqrt{2\bigl(1 \pm e^{-2|\alpha|^2}\bigr)}}.
$$

Because $\alpha \neq 0$, $1 - e^{-2|\alpha|^2} > 0$, so both normalizing denominators are strictly positive and $\dim \mathcal{C}_\alpha = 2$.

**(2) Exact dark-state manifold.** Every density operator $\rho \in \mathcal{T}_1(\mathcal{H})$ supported on $\mathcal{C}_\alpha$ (i.e., $P_{\mathcal{C}_\alpha} \rho P_{\mathcal{C}_\alpha} = \rho$, where $P_{\mathcal{C}_\alpha} = |\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^+| + |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^-|$) satisfies

$$
\mathcal{L}_2(\rho) = \kappa_2 \bigl(L \rho L^\dagger - \tfrac{1}{2}\{L^\dagger L, \rho\}\bigr) = 0, \qquad L := a^2 - \alpha^2.
$$

Thus the entire Bloch ball of qubit states supported on $\mathcal{C}_\alpha$ is an exact decoherence-free dark manifold of $\mathcal{L}_2$.

## Proof sketch

Write $|\psi\rangle = \sum_{n=0}^\infty c_n |n\rangle \in \mathcal{D}(a^2)$. The equation $(a^2 - \alpha^2)|\psi\rangle = 0$ reads $\sqrt{(n+1)(n+2)}\, c_{n+2} = \alpha^2 c_n$ for every $n \ge 0$. By induction on $k \ge 0$, the even and odd coefficients decouple and are uniquely determined by $c_0$ and $c_1$:

$$
c_{2k} = \frac{\alpha^{2k}}{\sqrt{(2k)!}}\, c_0, \qquad c_{2k+1} = \frac{\alpha^{2k}}{\sqrt{(2k+1)!}}\, c_1.
$$

Here $|\alpha\rangle = e^{-|\alpha|^2/2}\sum_{n=0}^\infty \frac{\alpha^n}{\sqrt{n!}}|n\rangle$ corresponds to the linked Fock-space coherent state $c_{\bar{\alpha}}$ (since that page defines $c_z$ with Fock coefficients $e^{-|z|^2/2}\bar{z}^n / \sqrt{n!}$; for real $\alpha$ the two coincide). Because $|\alpha\rangle$ has even part proportional to $|\mathcal{C}_\alpha^+\rangle$ and odd part proportional to $|\mathcal{C}_\alpha^-\rangle$ (and $\alpha \neq 0$), the general solution is a unique linear combination of $|\mathcal{C}_\alpha^+\rangle$ and $|\mathcal{C}_\alpha^-\rangle$, both of which lie in $\mathcal{D}(a^2)$. Hence $\ker(L_2) = \mathcal{C}_\alpha$. If $\rho$ is supported on $\mathcal{C}_\alpha$, then $L_2 \rho = 0$ and $\rho L_2^\dagger = 0$, so $\mathcal{L}_2(\rho) = 0$ identically.

## Depends on

- [Bosonic single-photon loss and two-photon dissipation Lindbladian](../../../open-quantum-systems-and-lindblad-dynamics/bosonic-photon-loss-and-two-photon-dissipation-lindbladian.md)
- [Bosonic cat codes and photon-number parity](../bosonic-cat-codes-and-photon-number-parity.md)
- [Fock-space coherent states](../../../../Analysis/complex-analysis/analytic-function-spaces/fock-space/fock-coherent.md)
- [Trace-class operators on an arbitrary Hilbert space](../../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md)

## Proof depends on

- [Bosonic single-photon loss and two-photon dissipation Lindbladian](../../../open-quantum-systems-and-lindblad-dynamics/bosonic-photon-loss-and-two-photon-dissipation-lindbladian.md)
- [Bosonic cat codes and photon-number parity](../bosonic-cat-codes-and-photon-number-parity.md)
- [Inner product of Fock-space coherent states](../../../../Analysis/complex-analysis/analytic-function-spaces/fock-space/inner-fock-coherent-fock-coherent.md)

## Sources

- M. Mirrahimi et al., *Dynamically protected cat-qubits: a new paradigm for universal quantum computation*, New J. Phys. 16 (2014), 045014, Section 2. [https://doi.org/10.1088/1367-2630/16/4/045014](https://doi.org/10.1088/1367-2630/16/4/045014)
- R. Azouit, A. Sarlette and P. Rouchon, *Well-posedness and convergence of the Lindblad master equation for a quantum harmonic oscillator with multi-photon drive and damping*, ESAIM: COCV 22 (2016), 1353–1369 (`arXiv:1511.03898`), Section 4, Theorem 2. [https://doi.org/10.1051/cocv/2016050](https://doi.org/10.1051/cocv/2016050), [https://arxiv.org/abs/1511.03898](https://arxiv.org/abs/1511.03898)

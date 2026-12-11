# Steady-state Bloch-sphere manifold and conserved invariants of two-photon dissipation

Under pure two-photon dissipation $\dot{\rho} = \kappa_2 \mathcal{D}[a^2 - \alpha^2](\rho)$ ($\kappa_2 > 0$, $\alpha \neq 0$), every initial state $\rho_0$ converges in trace norm to the unique steady state $\rho_\infty$ on the cat Bloch sphere determined by the conserved invariants $\Pi_+$, $\Pi_-$, and $J_{+-}$.

Let $\alpha \in \mathbb{C} \setminus \{0\}$, $\kappa_2 > 0$, and consider $\dot{\rho} = \mathcal{L}_2(\rho) = \kappa_2 \mathcal{D}[a^2 - \alpha^2](\rho)$ on $\ell^2(\mathbb{N})$. Let $\Pi_+ = \sum_{k=0}^\infty |2k\rangle\langle 2k|$ and $\Pi_- = \sum_{k=0}^\infty |2k+1\rangle\langle 2k+1|$ denote the orthogonal projectors onto the even- and odd-photon-number subspaces.

**(Theorem, Mirrahimi et al. 2014, Section 2, Eq. (2) and Appendix A, Eqs. (A.1)–(A.2); Azouit–Sarlette–Rouchon 2016, Section 4, Theorem 2 and Section 4.2, Theorem 3.)**

**(1) Completeness of the steady-state Bloch sphere.** A density operator $\rho \in \mathcal{T}_1(\ell^2(\mathbb{N}))$ satisfies $\mathcal{L}_2(\rho) = 0$ if and only if $\rho$ is supported on the two-dimensional cat code space $\mathcal{C}_\alpha = \operatorname{span}\{|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle\}$, i.e.,

$$
\rho = c_{++} |\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^+| + c_{--} |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^-| + c_{+-} |\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^-| + c_{+-}^* |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^+|
$$

with $c_{++}, c_{--} \ge 0$, $c_{++} + c_{--} = 1$, and $|c_{+-}|^2 \le c_{++} c_{--}$.

**(2) Conserved invariants and global convergence.** The dual dynamics preserves the bounded parity projectors $J_{++} = \Pi_+$, $J_{--} = \Pi_-$, and a bounded off-diagonal parity-coherence operator $J_{+-}$ given in Mirrahimi et al. 2014, Appendix A, eq. (A.2); Azouit–Sarlette–Rouchon 2016 (Section 4.2, Theorem 3) show that this dynamics has four linearly independent bounded Hermitian invariants, which include the identity and the parity operator. For every initial density operator $\rho_0 \in \mathcal{T}_1(\ell^2(\mathbb{N}))$, the solution $\rho(t)$ converges in trace norm as $t \to \infty$ to the unique asymptotic state $\rho_\infty \in \mathcal{S}(\mathcal{C}_\alpha)$ with Bloch coordinates

$$
c_{++} = \operatorname{Tr}(\Pi_+ \rho_0), \qquad c_{--} = \operatorname{Tr}(\Pi_- \rho_0), \qquad c_{+-} = \operatorname{Tr}(J_{+-}^\dagger \rho_0).
$$

## Proof sketch

Because $L_2$ preserves even and odd parity, $\Pi_+$ and $\Pi_-$ commute with $L_2$ and $L_2^\dagger$, so $\Pi_\pm$ are conserved. Using the Lyapunov functional $V(\rho) = \operatorname{Tr}\bigl((a^{\dagger 2} - \alpha^{*2})(a^2 - \alpha^2)\rho\bigr) \ge 0$ (Azouit–Sarlette–Rouchon 2016, Lemma 6 and Theorem 2), every trajectory converges in trace norm to $\mathcal{S}(\mathcal{C}_\alpha)$. Evaluating the explicit conserved operators $\Pi_+, \Pi_-, J_{+-}$ (Mirrahimi et al. 2014, Appendix A, Eqs. (A.1)–(A.2); Azouit–Sarlette–Rouchon 2016, Section 4.2, Theorem 3) at $t = 0$ and $t \to \infty$ fixes the asymptotic coordinates $(c_{++}, c_{--}, c_{+-})$ uniquely from $\rho_0$.

## Depends on

- [Exact two-dimensional dark code space of two-photon dissipation](two-photon-dissipation-dark-code-space.md)
- [Heisenberg adjoint Lindbladian and unitality](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/heisenberg-adjoint-lindbladian-and-unitality.md)

## Proof depends on

- [Exact two-dimensional dark code space of two-photon dissipation](two-photon-dissipation-dark-code-space.md)
- [Bosonic single-photon loss and two-photon dissipation Lindbladian](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/bosonic-photon-loss-and-two-photon-dissipation-lindbladian.md)
- [Heisenberg adjoint Lindbladian and unitality](../../../quantum-operations/open-quantum-systems-and-lindblad-dynamics/heisenberg-adjoint-lindbladian-and-unitality.md)

## Sources

- M. Mirrahimi et al., *Dynamically protected cat-qubits: a new paradigm for universal quantum computation*, New J. Phys. 16 (2014), 045014, Section 2, Eq. (2), and Appendix A, Eqs. (A.1)–(A.2). [https://doi.org/10.1088/1367-2630/16/4/045014](https://doi.org/10.1088/1367-2630/16/4/045014)
- R. Azouit, A. Sarlette and P. Rouchon, *Well-posedness and convergence of the Lindblad master equation for a quantum harmonic oscillator with multi-photon drive and damping*, ESAIM: COCV 22 (2016), 1353–1369, Section 4 (Lemma 6, Theorem 2) and Section 4.2 (Theorem 3). [https://doi.org/10.1051/cocv/2016050](https://doi.org/10.1051/cocv/2016050)

# Steady-state Bloch-ball manifold and conserved invariants of two-photon dissipation

Under pure two-photon dissipation $\dot{\rho} = \kappa_2 \mathcal{D}[a^2 - \alpha^2](\rho)$ ($\kappa_2 > 0$, $\alpha > 0$), solutions starting in the generator domain converge in trace norm to the steady-state Bloch ball $\mathcal{S}(\mathcal{C}_\alpha)$, and the asymptotic limit map extends by continuity to all trace-class density operators via the conserved invariants $\Pi_+$, $\Pi_-$, and $J_{+-}$.

Let $\alpha > 0$ be real (with general $\alpha \in \mathbb{C} \setminus \{0\}$ obtained by a phase rotation), let $\kappa_2 > 0$, and consider $\dot{\rho} = \mathcal{L}_2(\rho) = \kappa_2 \mathcal{D}[a^2 - \alpha^2](\rho)$ on $\mathcal{H} = \ell^2(\mathbb{N})$. Let $\Pi_+ = \sum_{k=0}^\infty |2k\rangle\langle 2k|$ and $\Pi_- = \sum_{k=0}^\infty |2k+1\rangle\langle 2k+1|$ denote the orthogonal projectors onto the even- and odd-photon-number subspaces. Following Azouit–Sarlette–Rouchon (2016, Section 2), let $\mathcal{K}_L(\mathcal{H})$ denote the Banach space of Hermitian trace-class operators with finite weighted norm $\|\rho\|_L = \operatorname{Tr}|(I + L^\dagger L)^{1/2}\rho(I + L^\dagger L)^{1/2}|$ ($L = a^2 - \alpha^2$), and let $\mathcal{D}(\mathcal{A}) \subset \mathcal{K}_L(\mathcal{H})$ be the domain of the generator $\mathcal{A} = -\mathcal{L}_2 / \kappa_2$.

**(Theorem, Azouit–Sarlette–Rouchon 2016, Section 4, Lemma 6 and Theorem 2, and Section 4.2, Theorem 3; Mirrahimi et al. 2014, Section 2, Eq. (2) and Appendix A.1, Eqs. (A.1)–(A.2).)**

**(1) Completeness of the steady-state Bloch ball.** A density operator $\rho \in \mathcal{D}(\mathcal{A})$ satisfies $\mathcal{L}_2(\rho) = 0$ if and only if $\rho$ is supported on the two-dimensional cat code space $\mathcal{C}_\alpha = \operatorname{span}\{|\mathcal{C}_\alpha^+\rangle, |\mathcal{C}_\alpha^-\rangle\}$, forming the Bloch ball $\mathcal{S}(\mathcal{C}_\alpha)$ of qubit density matrices

$$
\rho = c_{++} |\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^+| + c_{--} |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^-| + c_{+-} |\mathcal{C}_\alpha^+\rangle\langle\mathcal{C}_\alpha^-| + c_{+-}^* |\mathcal{C}_\alpha^-\rangle\langle\mathcal{C}_\alpha^+|
$$

with $c_{++}, c_{--} \ge 0$, $c_{++} + c_{--} = 1$, and $|c_{+-}|^2 \le c_{++} c_{--}$.

**(2) Domain-restricted convergence, conserved invariants, and continuous extension of the limit map.** For every initial density operator $\rho_0 \in \mathcal{D}(\mathcal{A}) \subset \mathcal{K}_L(\mathcal{H})$, the unique $C^1$ solution $\rho(t)$ of $\dot{\rho} = \mathcal{L}_2(\rho)$ converges in trace norm as $t \to \infty$ to a unique limit state $\rho_\infty(\rho_0) \in \mathcal{S}(\mathcal{C}_\alpha)$ (Azouit–Sarlette–Rouchon 2016, Theorem 2). Moreover, the space of bounded conserved invariants is four-dimensional, spanned by four linearly independent bounded Hermitian operators including $I$ and the parity operator $\Pi = \Pi_+ - \Pi_-$, and the linear limit map $\rho_0 \mapsto \rho_\infty(\rho_0)$ extends uniquely by continuity in trace norm from $\mathcal{D}(\mathcal{A})$ to all trace-class density operators $\rho_0 \in \mathcal{T}_1(\mathcal{H})$ (Azouit–Sarlette–Rouchon 2016, Section 4.2, Theorem 3). Writing this asymptotic map in terms of the bounded parity projectors $\Pi_\pm$ and the bounded off-diagonal parity-coherence invariant $J_{+-}$ of Mirrahimi et al. (2014, Appendix A.1, Eqs. (A.1)–(A.2)), the asymptotic Bloch coordinates are

$$
c_{++} = \operatorname{Tr}(\Pi_+ \rho_0), \qquad c_{--} = \operatorname{Tr}(\Pi_- \rho_0), \qquad c_{+-} = \operatorname{Tr}(J_{+-}^\dagger \rho_0).
$$

## Proof sketch

Because $L = a^2 - \alpha^2$ commutes with $\Pi$, $\Pi_+$ and $\Pi_-$ are conserved along trajectories in $\mathcal{D}(\mathcal{A})$. On $\mathcal{D}(\mathcal{A})$, the finite Lyapunov functional $V(\rho) = \operatorname{Tr}(L \rho L^\dagger) = \|\rho\|_L - 1 \ge 0$ satisfies $\frac{d}{dt} V(\rho(t)) \le -2\kappa_2 V(\rho(t))$ (Azouit–Sarlette–Rouchon 2016, Lemma 6 and Theorem 2), proving exponential decay of $V(\rho(t))$ and trace-norm convergence of $\rho(t)$ to $\mathcal{S}(\mathcal{C}_\alpha)$ for $\rho_0 \in \mathcal{D}(\mathcal{A})$. Trace-norm contractivity and density of $\mathcal{D}(\mathcal{A})$ in the Hermitian trace-class space then extend the limit map $\rho_0 \mapsto \rho_\infty(\rho_0)$ continuously to all $\rho_0 \in \mathcal{T}_1(\mathcal{H})$, yielding four linearly independent bounded invariants by duality (Azouit–Sarlette–Rouchon 2016, Section 4.2, Theorem 3; explicit formulas in Mirrahimi et al. 2014, Appendix A.1, Eqs. (A.1)–(A.2)).

## Depends on

- [Exact two-dimensional dark code space of two-photon dissipation](two-photon-dissipation-dark-code-space.md)
- [Heisenberg adjoint Lindbladian and unitality](../../../open-quantum-systems-and-lindblad-dynamics/heisenberg-adjoint-lindbladian-and-unitality.md)
- [Trace-class operators on an arbitrary Hilbert space](../../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md)

## Proof depends on

- [Exact two-dimensional dark code space of two-photon dissipation](two-photon-dissipation-dark-code-space.md)
- [Bosonic single-photon loss and two-photon dissipation Lindbladian](../../../open-quantum-systems-and-lindblad-dynamics/bosonic-photon-loss-and-two-photon-dissipation-lindbladian.md)
- [Heisenberg adjoint Lindbladian and unitality](../../../open-quantum-systems-and-lindblad-dynamics/heisenberg-adjoint-lindbladian-and-unitality.md)
- [Trace-class operators on an arbitrary Hilbert space](../../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md)

## Sources

- R. Azouit, A. Sarlette and P. Rouchon, *Well-posedness and convergence of the Lindblad master equation for a quantum harmonic oscillator with multi-photon drive and damping*, ESAIM: COCV 22 (2016), 1353–1369 (`arXiv:1511.03898`), Section 4 (Lemma 6, Theorem 2) and Section 4.2 (Theorem 3). [https://doi.org/10.1051/cocv/2016050](https://doi.org/10.1051/cocv/2016050), [https://arxiv.org/abs/1511.03898](https://arxiv.org/abs/1511.03898)
- M. Mirrahimi et al., *Dynamically protected cat-qubits: a new paradigm for universal quantum computation*, New J. Phys. 16 (2014), 045014, Section 2, Eq. (2), and Appendix A.1, Eqs. (A.1)–(A.2). [https://doi.org/10.1088/1367-2630/16/4/045014](https://doi.org/10.1088/1367-2630/16/4/045014)

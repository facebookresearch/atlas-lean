# Second-order adiabatic elimination for open quantum systems

For a two-timescale Lindblad master equation with fast decay $L_k = P_g L_k P_e$ from an excited subspace $P_e$ onto a ground subspace $P_g$ and weak coupling $V$, second-order adiabatic elimination yields an effective Lindblad generator on $P_g$ with explicit $H_{\mathrm{eff}}$ and $L_{\mathrm{eff}}^k$, and bipartite fast-slow systems likewise retain Lindblad form to second order.

**(1) Effective-operator adiabatic elimination of decaying excited states.** (Reiter–Sørensen 2012, Sections II and III.D.) Consider a finite-dimensional open quantum system $\mathcal{H} = \mathcal{H}_g \oplus \mathcal{H}_e$ with orthogonal projectors $P_g, P_e$ ($P_g + P_e = I$), excited-state Hamiltonian $H_e = P_e H_e P_e$, ground-state Hamiltonian $H_g = P_g H_g P_g$, jump operators $L_k = P_g L_k P_e$ decaying strictly from $\mathcal{H}_e$ into $\mathcal{H}_g$, and weak perturbative coupling $V = V_+ + V_-$ ($V_+ = P_e V P_g$, $V_- = V_+^\dagger = P_g V P_e$). Define the non-Hermitian excited-subspace Hamiltonian $H_{\mathrm{NH}} = H_e - \frac{i}{2}\sum_k L_k^\dagger L_k$, assumed invertible on $\mathcal{H}_e$. Under second-order perturbative adiabatic elimination of the weakly populated excited manifold $\mathcal{H}_e$, the reduced ground-state density operator $\rho_g = P_g \rho P_g$ obeys the effective Lindblad master equation

$$
\dot{\rho}_g = -i[H_{\mathrm{eff}}, \rho_g] + \sum_{k} \mathcal{D}[L_{\mathrm{eff}}^k](\rho_g),
$$

with effective Hermitian Hamiltonian and effective jump operators on $\mathcal{H}_g$ given by

$$
H_{\mathrm{eff}} = -\frac{1}{2}\, V_- \bigl(H_{\mathrm{NH}}^{-1} + (H_{\mathrm{NH}}^{-1})^\dagger\bigr) V_+ + H_g, \qquad L_{\mathrm{eff}}^k = L_k H_{\mathrm{NH}}^{-1} V_+.
$$

**(2) Bipartite formulation.** For $\frac{d}{dt}\rho = \mathcal{L}_A(\rho) + \varepsilon\bigl(-i[H_{\mathrm{int}}, \rho] + \mathcal{L}_B(\rho)\bigr)$ on $\mathcal{H}_A \otimes \mathcal{H}_B$, with $H_{\mathrm{int}} = \sum_k A_k \otimes B_k^\dagger$ and $\mathcal{L}_A$ driving every state of $\mathcal{H}_A$ exponentially to a unique steady state $\bar{\rho}_A$, the reduced dynamics of the slow state $\rho_s$ is of Lindblad form up to second order in $\varepsilon$ (Azouit–Chittaro–Sarlette–Rouchon 2017, Section 3, eqs. (12) and (19); general expansion in Section 2).

## Proof sketch

In (1), write the master equation in the interaction picture and expand to second order in the weak coupling $V_\pm$, setting $P_e \dot{\tilde{\rho}}^{(2)} P_e \approx 0$ (adiabatic elimination of the fast-decaying excited manifold). Evaluating the resulting perturbation integrals with $H_{\mathrm{NH}}$ invertible and transforming back to the Schrödinger picture uses $\sum_k (L_{\mathrm{eff}}^k)^\dagger L_{\mathrm{eff}}^k = -i V_-(H_{\mathrm{NH}}^{-1} - (H_{\mathrm{NH}}^{-1})^\dagger)V_+$ to regroup the ground-state evolution into the exact Lindblad form with $H_{\mathrm{eff}}$ and $L_{\mathrm{eff}}^k$ (Reiter–Sørensen 2012, Section III.D).

## Depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theorem](gksl-lindblad-generator-theorem.md)

## Proof depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theorem](gksl-lindblad-generator-theorem.md)
- [Quantum Zeno dynamics and projected evolution](quantum-zeno-dynamics-and-projected-evolution.md)

## Sources

- F. Reiter and A. S. Sørensen, *Effective operator formalism for open quantum systems*, Phys. Rev. A 85 (2012), 032111 (`arXiv:1112.2806`), Sections II and III.D. [https://doi.org/10.1103/PhysRevA.85.032111](https://doi.org/10.1103/PhysRevA.85.032111), [https://arxiv.org/abs/1112.2806](https://arxiv.org/abs/1112.2806)
- R. Azouit, F. Chittaro, A. Sarlette and P. Rouchon, *Towards generic adiabatic elimination for bipartite open quantum systems*, Quantum Sci. Technol. 2 (2017), 044011, Section 2 and Section 3, eqs. (12) and (19). [https://doi.org/10.1088/2058-9565/aa7f3f](https://doi.org/10.1088/2058-9565/aa7f3f)

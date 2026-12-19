# Kubo linear response formula and fluctuation–dissipation theorem

When a thermal equilibrium state at inverse temperature $\beta > 0$ is perturbed by $-h(t) B$, the linear response of an observable $A$ is governed by the causal response function $R_{AB}(t) = -\beta\,\partial_t \langle A(t) B(0) \rangle$ for $t > 0$.

Consider a classical Hamiltonian system (with Liouville operator $\mathcal{L}_0 = \{H_0, \cdot\}$) or an overdamped reversible Langevin diffusion (with potential $U$, friction $\gamma > 0$, diffusivity $D = (\beta\gamma)^{-1}$, and generator $\mathcal{L}_0 f = -\gamma^{-1} \nabla U \cdot \nabla f + D \Delta f$) at inverse temperature $\beta > 0$, with unperturbed stationary Gibbs distribution $\rho_{\mathrm{eq}} \propto e^{-\beta H_0}$ (respectively $e^{-\beta U}$) and equilibrium expectation $\langle \cdot \rangle_{\mathrm{eq}}$. For a small time-dependent external protocol $h : [0, \infty) \to \mathbb{R}$, bounded and piecewise continuous (so steps are allowed), coupling to a smooth bounded observable $B$ via the perturbed Hamiltonian $H(t) = H_0 - h(t) B$ (respectively perturbed potential $U(t) = U - h(t) B$), let $\langle A \rangle_{h}(t)$ be the perturbed expectation of a smooth observable $A$ started from $\rho_{\mathrm{eq}}$ at $t = 0$.

**Theorem (Kubo, 1957; classical and quantum fluctuation–dissipation theorem).**

1. (Classical Kubo linear response and FDT.) To first order in the perturbation amplitude $\|h\|_\infty \to 0$,

$$
\langle A \rangle_h(t) - \langle A \rangle_{\mathrm{eq}} = \int_0^t R_{AB}(t - s)\, h(s)\, ds + o(\|h\|_\infty),
$$

where the causal response function $R_{AB}(t)$ vanishes for $t < 0$ and for $t > 0$ obeys the *fluctuation–dissipation theorem* (written with centered $\delta A = A - \langle A\rangle_{\mathrm{eq}}$):

$$
R_{AB}(t) = -\beta\, \frac{d}{dt} \langle \delta A(t)\, \delta B(0) \rangle_{\mathrm{eq}}
\qquad (t > 0).
$$

For a step perturbation $h(s) = h_0 \mathbf{1}_{s \ge 0}$, integrating over $[0, t]$ yields the static susceptibility $\chi_{AB} = \beta\, \operatorname{Cov}_{\mathrm{eq}}(A, B)$ whenever $\langle \delta A(t) \delta B(0) \rangle_{\mathrm{eq}} \to 0$.

2. (Quantum Kubo formula and Callen–Welton relation.) For a finite-dimensional quantum system with Hermitian $H_0$, $A$, $B$, Heisenberg evolution $A(t) = e^{i H_0 t / \hbar} A e^{-i H_0 t / \hbar}$, and $\rho_{\mathrm{eq}} = e^{-\beta H_0}/Z$,

$$
R_{AB}(t) = \frac{i}{\hbar}\, \langle [A(t), B(0)] \rangle_{\mathrm{eq}} \qquad (t > 0).
$$

For finite-dimensional $H_0$ the correlation $\langle A(t) A(0) \rangle_{\mathrm{eq}}$ does not decay, so the one-sided Fourier susceptibility and the unsymmetrized power spectrum are tempered distributions in $\omega$, defined by the Abel limit and the distributional Fourier transform

$$
\hat{\chi}_{AA}(\omega) = \lim_{\eta \downarrow 0} \int_0^{\infty} e^{i\omega t - \eta t}\, R_{AA}(t)\, dt,
\qquad
S_{AA}(\omega) = \int_{-\infty}^{\infty} e^{i\omega t}\, \langle A(t) A(0) \rangle_{\mathrm{eq}}\, dt
$$

(the limit taken in the sense of tempered distributions; $S_{AA}$ is a finite sum of point masses at the Bohr frequencies). The KMS symmetry $S_{AA}(-\omega) = e^{-\beta \hbar \omega} S_{AA}(\omega)$ yields the Callen–Welton relation, as an identity of tempered distributions on $\mathbb{R}$:

$$
\operatorname{Im} \hat{\chi}_{AA}(\omega) = \frac{1 - e^{-\beta \hbar \omega}}{2\hbar}\, S_{AA}(\omega).
$$

## Depends on

- [Fokker–Planck detailed balance, zero probability flux, and reversibility](fokker-planck-detailed-balance-and-reversibility.md): equilibrium Gibbs stationarity and detailed balance
- [Liouville's theorem for Hamiltonian flows](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md): the flow of the time-dependent Hamiltonian
- [Standard Poisson bracket on $\mathbb{R}^{2n}$](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/liouville-arnold-theorem/poisson-bracket.md): the Liouville operator $\{H_0, \cdot\}$

## Proof depends on

- [Fokker–Planck detailed balance, zero probability flux, and reversibility](fokker-planck-detailed-balance-and-reversibility.md): Duhamel perturbation expansion around $\rho_{\mathrm{eq}} \propto e^{-\beta H_0}$
- [Liouville's theorem for Hamiltonian flows](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md): the Liouville equation for the perturbed density

## Sources

- R. Kubo, "Statistical-mechanical theory of irreversible processes. I", *Journal of the Physical Society of Japan* 12 (1957), 570–586, §§2–4, [doi:10.1143/JPSJ.12.570](https://doi.org/10.1143/JPSJ.12.570).
- H. B. Callen and T. A. Welton, "Irreversibility and generalized noise", *Physical Review* 83 (1951), 34–40, [doi:10.1103/PhysRev.83.34](https://doi.org/10.1103/PhysRev.83.34).
- U. M. B. Marconi, A. Puglisi, L. Rondoni, and A. Vulpiani, "Fluctuation–dissipation: Response theory in statistical physics", *Physics Reports* 461 (2008), 111–195, §2, [doi:10.1016/j.physrep.2008.02.002](https://doi.org/10.1016/j.physrep.2008.02.002).

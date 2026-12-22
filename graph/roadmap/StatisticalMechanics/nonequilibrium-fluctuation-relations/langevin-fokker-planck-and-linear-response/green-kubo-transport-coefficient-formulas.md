# Green–Kubo formulas for linear transport coefficients

Under integrable decay of equilibrium current autocorrelations, the Green–Kubo formulas express linear transport coefficients $L_{ij}$ (diffusivity, mobility, viscosity, conductivity) as time integrals $\beta \int_0^\infty \langle J_i(t) J_j(0) \rangle_{\mathrm{eq}}\,dt$.

Consider a classical Hamiltonian system with Hamiltonian $H_0$, in equilibrium at inverse temperature $\beta > 0$ with canonical distribution $\rho_{\mathrm{eq}} \propto e^{-\beta H_0}$, driven weakly by constant thermodynamic forces $F = (F_1, \dots, F_m) \in \mathbb{R}^m$ switched on at $t = 0$ through the perturbed Hamiltonian $H_F = H_0 - \sum_{j=1}^m F_j A_j$, with smooth bounded observables $A_j$ (Kubo's mechanical case). The conjugate microscopic currents are $J_i = \dot{A}_i$, the time derivatives along the unperturbed Hamiltonian flow, and they are centered, $\langle J_i \rangle_{\mathrm{eq}} = 0$. Assume the equilibrium current cross-correlation functions are absolutely integrable on $[0, \infty)$:

$$
\int_0^{\infty} \big|\langle J_i(t)\, J_j(0) \rangle_{\mathrm{eq}}\big|\, dt < \infty
\qquad \text{for all } 1 \le i, j \le m.
$$

**Theorem (Green, 1954; Kubo, 1957).**

1. (General Green–Kubo matrix.) The linear-response transport matrix $L_{ij} = \lim_{t\to\infty} \partial_{F_j} \langle J_i(t)\rangle_F|_{F = 0}$, where $\langle J_i(t)\rangle_F$ is the expectation at time $t$ under the dynamics of $H_F$ started from $\rho_{\mathrm{eq}}$, relating the asymptotic linear-response currents $\sum_j L_{ij} F_j$ to small constant driving forces switched on at $t = 0$ is given by

$$
L_{ij} = \beta \int_0^{\infty} \langle J_i(t)\, J_j(0) \rangle_{\mathrm{eq}}\, dt
\qquad (1 \le i, j \le m).
$$

2. (Self-diffusion / Einstein–Kubo formula.) For a tagged particle with stationary velocity process $v(t) \in \mathbb{R}^d$ having zero mean and componentwise integrable autocorrelations $\int_0^\infty |\langle v_a(t) v_b(0)\rangle|\, dt < \infty$ for all $1 \le a, b \le d$, the symmetric effective diffusion tensor satisfies

$$
D_{ab} = \lim_{t \to \infty} \frac{1}{2t}\, \langle (X_a(t) - X_a(0))(X_b(t) - X_b(0)) \rangle_{\mathrm{eq}} = \frac{1}{2} \int_0^{\infty} \Big(\langle v_a(t)\, v_b(0) \rangle_{\mathrm{eq}} + \langle v_b(t)\, v_a(0) \rangle_{\mathrm{eq}}\Big)\, dt
$$

(which reduces to $\int_0^\infty \langle v_a(t) v_b(0) \rangle_{\mathrm{eq}}\, dt$ when time-reversal symmetry holds with even velocity-product parity).

In particular, the symmetric part $\frac{1}{2}(L + L^\top)$ is positive semidefinite by Bochner's theorem, ensuring nonnegative entropy production $\dot{S} = \sum_{i,j} F_i L_{ij} F_j \ge 0$ in the linear-response regime.

## Depends on

- [Kubo linear response formula and fluctuation–dissipation theorem](kubo-linear-response-and-fluctuation-dissipation-theorem.md): Kubo linear response formula for perturbed equilibrium expectations
- [Liouville's theorem for Hamiltonian flows](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md): the flow of the time-dependent Hamiltonian
- [Standard Poisson bracket on $\mathbb{R}^{2n}$](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/liouville-arnold-theorem/poisson-bracket.md): the Liouville operator $\{H_0, \cdot\}$

## Proof depends on

- [Kubo linear response formula and fluctuation–dissipation theorem](kubo-linear-response-and-fluctuation-dissipation-theorem.md): time integration of the causal response function $R_{J_i A_j}(t) = \beta \langle J_i(t) J_j(0) \rangle_{\mathrm{eq}}$
- [Liouville's theorem for Hamiltonian flows](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md): the Liouville equation for the perturbed density

## Sources

- M. S. Green, "Markoff random processes and the statistical mechanics of time-dependent phenomena. II. Irreversible processes in fluids", *Journal of Chemical Physics* 22 (1954), 398–413, [doi:10.1063/1.1740082](https://doi.org/10.1063/1.1740082).
- R. Kubo, "Statistical-mechanical theory of irreversible processes. I", *Journal of the Physical Society of Japan* 12 (1957), 570–586, §4, [doi:10.1143/JPSJ.12.570](https://doi.org/10.1143/JPSJ.12.570).
- G. A. Pavliotis, *Stochastic Processes and Applications*, Springer, 2014, §4.7 and §6.2, [doi:10.1007/978-1-4939-1323-7](https://doi.org/10.1007/978-1-4939-1323-7).

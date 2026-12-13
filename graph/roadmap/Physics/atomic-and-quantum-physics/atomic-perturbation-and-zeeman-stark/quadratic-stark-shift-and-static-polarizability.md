# Quadratic Stark shift and static electric dipole polarizability

For a non-degenerate parity-definite ground state $|0\rangle$ in a uniform electric field $\mathcal{E}\hat{\mathbf{z}}$, the linear Stark shift vanishes and second-order perturbation theory lowers the energy by $\Delta E^{(2)} = -\frac{1}{2}\alpha_0\mathcal{E}^2$ with positive static polarizability $\alpha_0$; for $1s$ hydrogen, $\alpha_H = \frac{9}{2}(4\pi\varepsilon_0)a_0^3$.

**Theorem.** Let $H_0$ be a parity-invariant atomic Hamiltonian ($[H_0, \Pi] = 0$) with a non-degenerate ground state $|0\rangle$ of energy $E_0$ separated by a positive gap from all other discrete and continuum states, and consider the static electric-dipole perturbation $H_S = e\mathcal{E}z$ ($e > 0$, $\mathcal{E} \in \mathbb{R}$).

**1. Vanishing linear shift and negative quadratic shift.** Because $|0\rangle$ is a parity eigenstate and $\Pi z \Pi = -z$, the first-order Stark shift vanishes identically: $\Delta E^{(1)} = e\mathcal{E}\langle 0|z|0\rangle = 0$. The second-order Rayleigh–Schrödinger energy shift is

$$
\Delta E^{(2)} = -e^2\mathcal{E}^2 \sum_{k \ne 0} \frac{|\langle k | z | 0 \rangle|^2}{E_k - E_0} = -\frac{1}{2}\alpha_0\,\mathcal{E}^2 \le 0,
$$

where the sum runs over all excited discrete states and includes integration over the continuum, defining the nonnegative **static electric dipole polarizability**

$$
\alpha_0 = 2 e^2 \sum_{k \ne 0} \frac{|\langle k | z | 0 \rangle|^2}{E_k - E_0} \ge 0.
$$

In particular, a weak static electric field always lowers the ground-state energy (negative quadratic Stark shift).

**2. Exact ground-state polarizability of hydrogen (Dalgarno–Lewis).** For the nonrelativistic $1s$ ground state of hydrogen ($Z = 1$, Bohr radius $a_0 = 4\pi\varepsilon_0\hbar^2/(me^2)$), the first-order inhomogeneous Sternheimer equation $(H_0 - E_0)|\psi^{(1)}\rangle = -e\mathcal{E}z|1s\rangle$ has the exact closed-form Dalgarno–Lewis solution

$$
\psi^{(1)}(\mathbf{r}) = -\frac{m e\mathcal{E} a_0}{\hbar^2}\left(\frac{r^2}{2} + a_0 r\right)\cos\theta\,\psi_{1s}(\mathbf{r}),
$$

yielding

$$
\Delta E_{1s}^{(2)} = -\frac{9}{4}(4\pi\varepsilon_0)a_0^3\mathcal{E}^2, \qquad \alpha_H = \frac{9}{2}(4\pi\varepsilon_0)a_0^3.
$$

## Context

Connects second-order perturbation theory to measurable atomic dipole polarizability and demonstrates the exact Dalgarno–Lewis differential method that sums both discrete and continuum intermediate states.

## Depends on

- [Second-order energy correction](../../../Chemistry/quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/pert-e2.md)
- [Hydrogen 1s radial function](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/hydrogen-radial10.md)

## Proof depends on

- [Second-order energy correction](../../../Chemistry/quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/pert-e2.md)
- [Hydrogen 1s radial function](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/hydrogen-radial10.md)

## Expansion

Parity invariance gives $\langle 0|z|0\rangle = -\langle 0|z|0\rangle = 0$. Since $E_k > E_0$ for every $k \ne 0$ in the ground state, every term in $\alpha_0$ is nonnegative, giving $\Delta E^{(2)} \le 0$. For $1s$ hydrogen, substitute $\psi^{(1)} = F(r)\cos\theta\,\psi_{1s}$ into $(H_0 - E_{1s})\psi^{(1)} = -e\mathcal{E}r\cos\theta\,\psi_{1s}$ to verify $F(r) = -(me\mathcal{E} a_0/\hbar^2)(r^2/2 + a_0 r)$ (orthogonal to $|1s\rangle$ by angular $\cos\theta$ integration), then evaluate $\Delta E^{(2)} = e\mathcal{E}\langle 1s|z|\psi^{(1)}\rangle$ using $\int_0^\infty u^n e^{-2u}\,du = n!/2^{n+1}$ to obtain $-\frac{9}{4}(4\pi\varepsilon_0)a_0^3\mathcal{E}^2$.

## Sources

- A. Dalgarno and J. T. Lewis, "The exact calculation of long-range forces between atoms by perturbation theory", *Proceedings of the Royal Society of London A* 233, 70–74 (1955), [doi.org](https://doi.org/10.1098/rspa.1955.0246).
- J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics*, 3rd ed. (Cambridge University Press, 2020), Section 5.1.5, pp. 296–300, [doi.org](https://doi.org/10.1017/9781108587280).
- L. D. Landau and E. M. Lifshitz, *Quantum Mechanics (Non-Relativistic Theory)*, 3rd ed. (Pergamon, 1977), Section 76, p. 284.

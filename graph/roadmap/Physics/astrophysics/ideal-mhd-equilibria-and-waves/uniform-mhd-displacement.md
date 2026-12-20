# Linear displacement model for uniform ideal MHD

Use a compressible perfect gas at rest in $\mathbb R^3$. Neglect gravity, electrical resistance, heat exchange and viscosity. Take density $\rho>0$, gas pressure $p>0$ and magnetic induction $B\in\mathbb R^3$ constant throughout the equilibrium. Fix the adiabatic exponent $\gamma>1$ and permeability $\mu_0>0$.

The model retains terms of first order in small adiabatic perturbations about this uniform equilibrium.

**Definition.** Take a $C^2$ displacement field $\xi(x,t)$ of position $x\in\mathbb R^3$ and time $t\in\mathbb R$, with values in $\mathbb R^3$ or, by linear extension, $\mathbb C^3$. Write $L=B\cdot\nabla$ and let $\delta u$, $\delta\rho$, $\delta B$ and $\delta\Pi$ denote velocity, density, field and total pressure perturbations at fixed position. Use the displacement convention with no added time-independent perturbations:

$$
\begin{aligned}
\delta u&=\partial_t\xi,\\
\delta\rho&=-\rho\nabla\cdot\xi,\\
\delta B&=\nabla\times(\xi\times B)=L\xi-B\,\nabla\cdot\xi,\\
\delta\Pi&=-\gamma p\,\nabla\cdot\xi+\frac{B\cdot\delta B}{\mu_0}.
\end{aligned}
$$

A solution satisfies the equation

$$
\rho\,\partial_t^2\xi=-\nabla\delta\Pi+\frac{L\delta B}{\mu_0}
$$

pointwise. All spatial operators act at fixed $t$.

## Depends on

- [Mass, induction, momentum and thermal balances in ideal MHD](ideal-mhd-dynamics.md)
- [Magnetic pressure and tension](magnetic-pressure-and-tension.md)

## Proof depends on

None.

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, §5, pp. 28–29, (5.1)–(5.9), including the integration convention after (5.3). We keep $\delta B$ in the pressure and momentum equations rather than substituting it out.
- T. Van Doorsselaere, N. Magyar, M. V. Sieyra and M. Goossens, [*The magnetohydrodynamic equations in terms of waveframe variables*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/magnetohydrodynamic-equations-in-terms-of-waveframe-variables/1BE5B5C90D7C79991BF89ACCEC467760), J. Plasma Phys. 90 (2024), 905900113, §2.1, p. 3, (2.2)–(2.6), for their choice of total pressure and adiabatic model; §2.2, pp. 6–7, for homogeneous linearisation in waveframe variables. We use Ogilvie's displacement variables instead.

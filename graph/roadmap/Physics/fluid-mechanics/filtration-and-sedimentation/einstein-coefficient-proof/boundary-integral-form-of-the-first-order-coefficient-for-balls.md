# Boundary-integral form of the first-order coefficient for balls

For balls with independent identically distributed radii, independent of their centres, the first-order coefficient of the effective viscosity is the intensity times the mean $d$-th power of the radius times half the work of the imposed strain against the traction on the unit sphere in the rigid-ball problem.

Let $\mathcal P = \{x_n\}_n$, the particles $I_n = x_n + I_n^\circ$ and $\rho > 0$ be as on the page [effective viscosity tensor of a suspension of rigid particles](../effective-viscosity-tensor-of-a-rigid-suspension.md), with its stationarity, disjointness and $\rho$-regularity assumptions and its notation $\mathbb M_0^{\mathrm{sym}}$ and $D(\psi)$. Assume that the particles are balls, $I_n = B(x_n, r_n)$, whose radii $r_n$ are independent identically distributed random variables, independent of $\mathcal P$. Let $\lambda = \mathbb E[\#(\mathcal P \cap Q)]$ be the intensity of $\mathcal P$, where $Q = [-1/2, 1/2)^d$, let $B$ be the unit ball with outer unit normal $\nu$, and let $\tilde\psi_E^\circ$, $\tilde\Sigma_E^\circ$ and $\sigma$ be the solution of the rigid-ball problem and the stress of the page [strain flow past a rigid ball](strain-flow-past-a-rigid-ball.md).

*First-order coefficient.* For $E \in \mathbb M_0^{\mathrm{sym}}$ and each $n$ let $\psi_E^{\{n\}}$ be the unique decaying solution of the single-particle problem: with pressure $\Sigma_E^{\{n\}}$, it solves $-\Delta\psi_E^{\{n\}} + \nabla\Sigma_E^{\{n\}} = 0$ and $\operatorname{div}\psi_E^{\{n\}} = 0$ in $\mathbb R^d \setminus I_n$, $D(\psi_E^{\{n\}} + Ex) = 0$ in $I_n$, and $\int_{\partial I_n}\sigma(\psi_E^{\{n\}} + Ex, \Sigma_E^{\{n\}})\nu = 0$, $\int_{\partial I_n}\Theta(x - x_n)\cdot\sigma(\psi_E^{\{n\}} + Ex, \Sigma_E^{\{n\}})\nu = 0$ for every skew-symmetric $\Theta$. Let $\bar B^1$ be the symmetric operator on $\mathbb M_0^{\mathrm{sym}}$ with

$$
E : \bar B^1 E = \mathbb E\Big[\sum_n \frac{\mathbf 1_{0 \in I_n}}{|I_n|}\int_{\mathbb R^d}\big|D(\psi_E^{\{n\}})\big|^2\Big].
$$

**Statement.** For every $E \in \mathbb M_0^{\mathrm{sym}}$,

$$
E : \bar B^1 E = \frac12\,\lambda\,\mathbb E\big[r_n^d\big]\int_{\partial B} Ex\cdot\sigma\big(\tilde\psi_E^\circ + Ex, \tilde\Sigma_E^\circ\big)\,\nu.
$$

## Depends on

- [Effective viscosity tensor of a suspension of rigid particles](../effective-viscosity-tensor-of-a-rigid-suspension.md)
- [Strain flow past a rigid ball in $\mathbb R^d$](strain-flow-past-a-rigid-ball.md)

## Proof depends on

None.

## Expansion

The source reaches this formula in three steps, none of which it writes out. First, under independent shapes the definition of $\bar B^1$ becomes $\lambda$ times the expected dissipation of one isolated particle (Section 2.6, p. 41). Second, for balls a scaling to the unit ball turns this into $\lambda\,\mathbb E[r_n^d]\int_{\mathbb R^d}|D(\tilde\psi_E^\circ)|^2$ (p. 42). Third, the energy identity of the rigid-ball problem turns that dissipation into half the boundary integral above (p. 42). This node is to be broken down by supplying these three arguments.

## Sources

- M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, Memoirs of the European Mathematical Society 7, EMS Press (2023), [doi:10.4171/MEMS/7](https://doi.org/10.4171/MEMS/7): Section 1.2.2, Eq. (1.5), p. 5 (the single-particle problem); Section 1.3.2, the intensity, p. 9; Section 2.1, Eq. (2.5), p. 23, and Proposition 2.2 with Assumption (Indep), p. 24; Section 2.6, Eq. (2.40) and the displays before it, pp. 41–42.

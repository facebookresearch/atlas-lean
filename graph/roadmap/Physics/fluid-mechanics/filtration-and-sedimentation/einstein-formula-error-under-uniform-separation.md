# Einstein's formula with an interaction error under uniform separation

For uniformly separated rigid particles, the effective viscosity tensor equals the identity plus the sum of the single-particle contributions, up to an error bounded by the two-point intensity of the particle centers times a logarithm.

Let $\mathcal P = \{x_n\}_n$, the particles $I_n = x_n + I_n^\circ$, $I = \bigcup_n I_n$ and $\rho > 0$ be as on the page [effective viscosity tensor of a suspension of rigid particles](effective-viscosity-tensor-of-a-rigid-suspension.md), with its stationarity, disjointness and $\rho$-regularity assumptions, and let $\bar B$ be the effective viscosity tensor defined there. Assume moreover **uniform separation**: $(I_n + \rho B) \cap (I_m + \rho B) = \emptyset$ almost surely for all $n \ne m$, where $B$ is the unit ball.

*Intensities.* Let $Q_r(z) = z + [-r/2, r/2]^d$ and $\ell = \inf_{n \ne m}|x_n - x_m|_\infty$, which is almost surely a positive constant. Let $\lambda = \mathbb E[\#(\mathcal P \cap Q_1(0))]$ be the intensity of $\mathcal P$, and let

$$
\lambda_2 = \sup_{z_1, z_2 \in \mathbb R^d}\mathbb E\Big[\sum_{n_1 \ne n_2}\ell^{-d}\,\mathbf 1_{Q_\ell(z_1)}(x_{n_1})\,\ell^{-d}\,\mathbf 1_{Q_\ell(z_2)}(x_{n_2})\Big]
$$

be its two-point intensity.

*First-order coefficient.* For $E \in \mathbb M_0^{\mathrm{sym}}$ and each $n$ let $\psi_E^{\{n\}}$ be the unique decaying solution of the single-particle problem: with pressure $\Sigma_E^{\{n\}}$ and stress $\sigma = 2D(\psi_E^{\{n\}} + Ex) - \Sigma_E^{\{n\}}\mathrm{Id}$, it solves $-\Delta\psi_E^{\{n\}} + \nabla\Sigma_E^{\{n\}} = 0$ and $\operatorname{div}\psi_E^{\{n\}} = 0$ in $\mathbb R^d \setminus I_n$, $D(\psi_E^{\{n\}} + Ex) = 0$ in $I_n$, and $\int_{\partial I_n}\sigma\nu = 0$, $\int_{\partial I_n}\Theta(x - x_n)\cdot\sigma\nu = 0$ for every skew-symmetric $\Theta$ (no net force or torque on the particle). Define the symmetric operator $\bar B^1$ on $\mathbb M_0^{\mathrm{sym}}$ by

$$
E : \bar B^1 E = \mathbb E\Big[\sum_n \frac{\mathbf 1_{0 \in I_n}}{|I_n|}\int_{\mathbb R^d}\big|D(\psi_E^{\{n\}})\big|^2\Big].
$$

**Statement.** There is a constant $C$ depending only on $d$ and $\rho$ such that $\bar B$ is finite and

$$
\big|\bar B - (\mathrm{Id} + \bar B^1)\big| \le C\,\lambda_2\log\Big(2 + \frac{\lambda}{\lambda_2}\Big),
$$

and $C^{-1}\lambda \le |\bar B^1| \le C\lambda$. Here $|\cdot|$ is the operator norm on $\mathbb M_0^{\mathrm{sym}}$ and $\mathrm{Id}$ is its identity.

## Depends on

- [Effective viscosity tensor of a suspension of rigid particles](effective-viscosity-tensor-of-a-rigid-suspension.md)

## Proof depends on

- [Single-particle Voronoi-cell bounds on the effective viscosity under uniform separation](voronoi-cell-bounds-on-the-effective-viscosity.md)
- [Dirichlet–Neumann energy gap on a Voronoi cell](dirichlet-neumann-energy-gap-on-a-voronoi-cell.md)
- [Interparticle-distance sums bounded by the one- and two-point intensities](interparticle-distance-sums-and-intensities.md)
- [First-order coefficient comparable to the intensity](first-order-coefficient-comparable-to-the-intensity.md)

## Expansion

The source's proof of Theorem 2.1 combines the steps above (published memoir, Section 2.2, pp. 26–28). The [Voronoi-cell bounds](voronoi-cell-bounds-on-the-effective-viscosity.md) and the [Dirichlet–Neumann energy gap](dirichlet-neumann-energy-gap-on-a-voronoi-cell.md) bound $|\bar B - (\mathrm{Id} + \bar B^1)|$ by a constant times the average, over the particles containing the origin, of $\mu(\rho_n)\mathbf 1_{\rho_n < 1} + \rho_n^{-d}\mathbf 1_{\rho_n \ge 1}$, with $\rho_n$ and $\mu$ as on the energy-gap page (Eq. (2.16)). Under uniform separation every $\rho_n$ is at least $\rho$, and the source bounds this average with the [interparticle-distance sum estimate](interparticle-distance-sums-and-intensities.md) for $g(r) = \langle r\rangle^{-d}$, where $\langle r\rangle = (1 + r^2)^{1/2}$, which leaves a constant times

$$
\lambda_2 + \int_{(\ell/2 - 1)_+}^\infty \langle r\rangle^{-d-1}\big(\lambda_2\langle r\rangle^d \wedge \lambda\big)\,dr
$$

(Step 2, p. 28). The bounds on $|\bar B^1|$ are the page [first-order coefficient comparable to the intensity](first-order-coefficient-comparable-to-the-intensity.md).

What remains is to estimate this integral by a constant times $\lambda_2\log(2 + \lambda/\lambda_2)$. The source states the resulting bound, Eq. (2.4), after estimating the integral, without writing that computation (p. 28).

## Sources

- M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, Memoirs of the European Mathematical Society, EMS Press (2023), [doi:10.4171/MEMS/7](https://doi.org/10.4171/MEMS/7); read in [arXiv:2008.03837v3](https://arxiv.org/abs/2008.03837v3): Section 1.2.1, Eq. (1.5) (the single-particle problem); Section 1.3.2, Eqs. (1.11), (1.13) and (1.14) (intensity, minimal distance and multi-point intensities); Section 2.1, Assumption (Hunif ρ) and Theorem 1, Eqs. (2.4)–(2.5), in the uniformly separated case.
- M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, Memoirs of the European Mathematical Society 7, EMS Press (2023), [doi:10.4171/MEMS/7](https://doi.org/10.4171/MEMS/7), published memoir: Theorem 2.1 with Eqs. (2.4)–(2.5), pp. 22–23, and its proof, Eq. (2.16) and Steps 1–2, pp. 26–28.

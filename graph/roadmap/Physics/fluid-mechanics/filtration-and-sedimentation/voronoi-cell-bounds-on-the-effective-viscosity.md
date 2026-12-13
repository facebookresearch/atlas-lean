# Single-particle Voronoi-cell bounds on the effective viscosity under uniform separation

For uniformly separated rigid particles, the error in the first-order expansion of the effective viscosity tensor is bounded by the average, over the particles containing the origin, of the gap between the Dirichlet and Neumann single-particle energies on their Voronoi cells.

Let $\mathcal P = \{x_n\}_n$, the particles $I_n = x_n + I_n^\circ$, $I = \bigcup_n I_n$ and $\rho > 0$ be as on the page [effective viscosity tensor of a suspension of rigid particles](effective-viscosity-tensor-of-a-rigid-suspension.md), with its stationarity, disjointness and $\rho$-regularity assumptions, and let $\bar B$ be the effective viscosity tensor defined there. Assume moreover **uniform separation**: $(I_n + \rho B) \cap (I_m + \rho B) = \emptyset$ almost surely for all $n \ne m$, where $B$ is the unit ball. Let $V_n$, $\mathcal E_{n,D}(E)$ and $\mathcal E_{n,N}(E)$ be the Voronoi cells and the Dirichlet and Neumann cell energies of the page [Dirichlet–Neumann energy gap on a Voronoi cell](dirichlet-neumann-energy-gap-on-a-voronoi-cell.md).

*First-order coefficient.* For $E \in \mathbb M_0^{\mathrm{sym}}$ and each $n$ let $\psi_E^{\{n\}}$ be the unique decaying solution of the single-particle problem: with pressure $\Sigma_E^{\{n\}}$ and stress $\sigma = 2D(\psi_E^{\{n\}} + Ex) - \Sigma_E^{\{n\}}\mathrm{Id}$, it solves $-\Delta\psi_E^{\{n\}} + \nabla\Sigma_E^{\{n\}} = 0$ and $\operatorname{div}\psi_E^{\{n\}} = 0$ in $\mathbb R^d \setminus I_n$, $D(\psi_E^{\{n\}} + Ex) = 0$ in $I_n$, and $\int_{\partial I_n}\sigma\nu = 0$, $\int_{\partial I_n}\Theta(x - x_n)\cdot\sigma\nu = 0$ for every skew-symmetric $\Theta$. Let $\bar B^1$ be the symmetric operator on $\mathbb M_0^{\mathrm{sym}}$ with

$$
E : \bar B^1 E = \mathbb E\Big[\sum_n \frac{\mathbf 1_{0 \in I_n}}{|I_n|}\int_{\mathbb R^d}\big|D(\psi_E^{\{n\}})\big|^2\Big].
$$

**Statement.** There is a constant $C$ depending only on $d$ and $\rho$ such that for every $E \in \mathbb M_0^{\mathrm{sym}}$

$$
\Big|E : \big(\bar B - (\mathrm{Id} + \bar B^1)\big)E\Big| \le C\,\mathbb E\Big[\sum_n \frac{\mathbf 1_{0 \in I_n}}{|I_n|}\big(\mathcal E_{n,D}(E) - \mathcal E_{n,N}(E)\big)\Big],
$$

where $\mathrm{Id}$ is the identity of $\mathbb M_0^{\mathrm{sym}}$, so that $E : \mathrm{Id}\,E = |E|^2$.

## Depends on

- [Effective viscosity tensor of a suspension of rigid particles](effective-viscosity-tensor-of-a-rigid-suspension.md)
- [Dirichlet–Neumann energy gap on a Voronoi cell](dirichlet-neumann-energy-gap-on-a-voronoi-cell.md)

## Proof depends on

None.

## Expansion

This node is to be broken down along the source's proof in Section 2.4, with the preliminary Lemma 2.7 of Section 2.3. The steps are: the identity writing the expectation of an integrable stationary field as the expectation of its averages over the Voronoi cells of the particles containing the origin (Lemma 2.7, Eq. (2.23)); the upper bound of $E : \bar B E$ by $|E|^2$ plus the averaged Dirichlet energies, obtained by testing the variational definition of $\bar B$ with the Dirichlet minimizers of all cells, extended by zero and summed (Step 1, Eq. (2.30)); the lower bound by $|E|^2$ plus the averaged Neumann energies, obtained by testing each Neumann problem with the restriction to the cell of the corrector, the minimizer of the variational definition (Step 2, Eq. (2.32)); and the comparison $\mathcal E_{n,N}(E) \le \mathcal E_{n,\infty}(E) \le \mathcal E_{n,D}(E)$ with the whole-space single-particle energy $\mathcal E_{n,\infty}(E) = \int_{\mathbb R^d}|D(\psi_E^{\{n\}})|^2$, whose average is $E : \bar B^1 E$ (Step 3, with Eqs. (2.11) and (2.29)).

## Sources

- M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, Memoirs of the European Mathematical Society 7, EMS Press (2023), [doi:10.4171/MEMS/7](https://doi.org/10.4171/MEMS/7): Section 1.2.2, Eq. (1.5), p. 5 (the single-particle problem); Section 2.1, Assumption (H^unif_ρ), p. 21, and Eq. (2.5), p. 23; Section 2.2, Eq. (2.11), p. 25, and Lemma 2.3, Eq. (2.13), p. 26, in the uniformly separated case; proof in Section 2.4, pp. 36–38, with Lemma 2.7, Eq. (2.23), p. 32.

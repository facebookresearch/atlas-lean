# First-order coefficient comparable to the intensity

For uniformly separated rigid particles, the operator norm of the first-order coefficient in Einstein's expansion of the effective viscosity is bounded above and below by constant multiples of the intensity of the particle centres.

Let $\mathcal P = \{x_n\}_n$, the particles $I_n = x_n + I_n^\circ$ and $\rho > 0$ be as on the page [effective viscosity tensor of a suspension of rigid particles](effective-viscosity-tensor-of-a-rigid-suspension.md), with its stationarity, disjointness and $\rho$-regularity assumptions and its notation $\mathbb M_0^{\mathrm{sym}}$, $|E|$ and $D(\psi)$. Assume moreover **uniform separation**: $(I_n + \rho B) \cap (I_m + \rho B) = \emptyset$ almost surely for all $n \ne m$, where $B$ is the unit ball. Let $\lambda = \mathbb E[\#(\mathcal P \cap Q)]$ be the intensity of $\mathcal P$, where $Q = [-1/2, 1/2)^d$.

*First-order coefficient.* For $E \in \mathbb M_0^{\mathrm{sym}}$ and each $n$ let $\psi_E^{\{n\}}$ be the unique decaying solution of the single-particle problem: with pressure $\Sigma_E^{\{n\}}$ and stress $\sigma = 2D(\psi_E^{\{n\}} + Ex) - \Sigma_E^{\{n\}}\mathrm{Id}$, it solves $-\Delta\psi_E^{\{n\}} + \nabla\Sigma_E^{\{n\}} = 0$ and $\operatorname{div}\psi_E^{\{n\}} = 0$ in $\mathbb R^d \setminus I_n$, $D(\psi_E^{\{n\}} + Ex) = 0$ in $I_n$, and $\int_{\partial I_n}\sigma\nu = 0$, $\int_{\partial I_n}\Theta(x - x_n)\cdot\sigma\nu = 0$ for every skew-symmetric $\Theta$. Let $\bar B^1$ be the symmetric operator on $\mathbb M_0^{\mathrm{sym}}$ with

$$
E : \bar B^1 E = \mathbb E\Big[\sum_n \frac{\mathbf 1_{0 \in I_n}}{|I_n|}\int_{\mathbb R^d}\big|D(\psi_E^{\{n\}})\big|^2\Big].
$$

**Statement.** There is a constant $C$ depending only on $d$ and $\rho$ such that

$$
C^{-1}\lambda \le |\bar B^1| \le C\lambda,
$$

where $|\cdot|$ is the operator norm on $\mathbb M_0^{\mathrm{sym}}$.

## Depends on

- [Effective viscosity tensor of a suspension of rigid particles](effective-viscosity-tensor-of-a-rigid-suspension.md)

## Proof depends on

None.

## Expansion

The source states both bounds in Theorem 2.1. For the upper bound, the proof of Lemma 2.3 notes that an energy estimate for the whole-space single-particle problem, using Bogovskii's construction, bounds $\int_{\mathbb R^d}|D(\psi_E^{\{n\}})|^2$ by a constant times $|E|^2$, and writes $E : \bar B^1 E$ as the average of these energies over the particles containing the origin (Section 2.4, Eq. (2.29)). The lower bound $C^{-1}\lambda \le |\bar B^1|$ is stated in Theorem 2.1 without a written argument; this node is to be broken down by supplying one.

## Sources

- M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, Memoirs of the European Mathematical Society 7, EMS Press (2023), [doi:10.4171/MEMS/7](https://doi.org/10.4171/MEMS/7): Section 1.2.2, Eq. (1.5), p. 5 (the single-particle problem); Section 1.3.2, the intensity, p. 9; Section 2.1, Assumption (H^unif_ρ), p. 21, and Theorem 2.1 with Eq. (2.5), pp. 22–23 (the two-sided bound on the first-order coefficient); Section 2.4, Eq. (2.29) and the energy estimate before it, p. 36.

# Interparticle-distance sums bounded by the one- and two-point intensities

For uniformly separated rigid particles, the average over the particles containing the origin of a decreasing function of the interparticle distance is bounded by the two-point intensity of the centres times the function's maximum, plus an integral of its derivative against the smaller of the one-point intensity and the two-point intensity times a volume growing like $r^d$.

Let $\mathcal P = \{x_n\}_n$, the particles $I_n = x_n + I_n^\circ$ and $\rho > 0$ be as on the page [effective viscosity tensor of a suspension of rigid particles](effective-viscosity-tensor-of-a-rigid-suspension.md), with its stationarity, disjointness and $\rho$-regularity assumptions. Assume moreover **uniform separation**: $(I_n + \rho B) \cap (I_m + \rho B) = \emptyset$ almost surely for all $n \ne m$, where $B$ is the unit ball. Let $\rho_n = \tfrac12\min_{m \ne n}\operatorname{dist}(I_n, I_m)$ be half the distance from $I_n$ to the other particles, and $\langle r\rangle = (1 + r^2)^{1/2}$.

*Intensities.* Let $Q_r(z) = z + [-r/2, r/2)^d$ and $\ell = \inf_{n \ne m}|x_n - x_m|_\infty$, the minimal distance of the centres, which is almost surely a positive constant. Let $\lambda = \mathbb E[\#(\mathcal P \cap Q_1(0))]$ be the intensity of $\mathcal P$ and

$$
\lambda_2 = \sup_{z_1, z_2 \in \mathbb R^d}\mathbb E\Big[\sum_{n_1 \ne n_2}\ell^{-d}\,\mathbf 1_{Q_\ell(z_1)}(x_{n_1})\,\ell^{-d}\,\mathbf 1_{Q_\ell(z_2)}(x_{n_2})\Big]
$$

its two-point intensity.

**Statement.** There is a constant $C$ depending only on $d$ and $\rho$ such that for every bounded nonincreasing function $g : [0, \infty) \to \mathbb R$ that is locally absolutely continuous and tends to $0$ at infinity,

$$
\mathbb E\Big[\sum_n \frac{\mathbf 1_{0 \in I_n}}{|I_n|}\,g(\rho_n)\Big] \le C\Big(\lambda_2\,\sup_{r \ge 0}|g(r)| + \int_{(\ell/2 - 1)_+}^\infty |g'(r)|\,\big(\lambda_2\langle r\rangle^d \wedge \lambda\big)\,dr\Big).
$$

## Depends on

- [Effective viscosity tensor of a suspension of rigid particles](effective-viscosity-tensor-of-a-rigid-suspension.md)

## Proof depends on

None.

## Sources

- M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, Memoirs of the European Mathematical Society 7, EMS Press (2023), [doi:10.4171/MEMS/7](https://doi.org/10.4171/MEMS/7): Section 1.3.2, the intensity and Eqs. (1.13)–(1.14), p. 9; Section 1.4.1, p. 15 (the centres are hardcore under Assumption (Hρ)); Section 2.1, Eq. (2.1) and Assumption (H^unif_ρ), p. 21; Section 2.2, proof of Theorem 2.1, Step 1, Eq. (2.17), p. 27, with its proof through Eqs. (2.18)–(2.20).

# Einstein's first-order coefficient for independent particle shapes

When the particle shapes are independent copies of one random shape, independent of the centers, the first-order term of the effective viscosity is the intensity times the dissipation of one isolated particle; for spheres it is Einstein's $\tfrac{d+2}{2}\phi\,\mathrm{Id}$.

Let $\mathcal P = \{x_n\}_n$, $I_n = x_n + I_n^\circ$ and $\rho > 0$ be as on the page [effective viscosity tensor of a suspension of rigid particles](effective-viscosity-tensor-of-a-rigid-suspension.md), with its stationarity, disjointness and $\rho$-regularity assumptions, let $\lambda$ be the intensity of $\mathcal P$, and let $\bar B^1$ be the first-order coefficient defined on the page [Einstein's formula with an interaction error under uniform separation](einstein-formula-error-under-uniform-separation.md). Assume moreover **independent shapes**: the $I_n^\circ$ are independent identically distributed copies of a random open subset $I^\circ$ of the unit ball, independent of $\mathcal P$.

For $E \in \mathbb M_0^{\mathrm{sym}}$ let $\psi_E^\circ$ be the unique decaying solution of the single-particle problem for $I^\circ$: with pressure $\Sigma_E^\circ$ and stress $\sigma = 2D(\psi_E^\circ + Ex) - \Sigma_E^\circ\mathrm{Id}$, it solves $-\Delta\psi_E^\circ + \nabla\Sigma_E^\circ = 0$ and $\operatorname{div}\psi_E^\circ = 0$ in $\mathbb R^d \setminus I^\circ$, $D(\psi_E^\circ) + E = 0$ in $I^\circ$, and $\int_{\partial I^\circ}\sigma\nu = 0$, $\int_{\partial I^\circ}\Theta x\cdot\sigma\nu = 0$ for every skew-symmetric $\Theta$.

**Statement.**

1. $\bar B^1 = \lambda\,\hat B^1$, where $\hat B^1$ is the symmetric operator on $\mathbb M_0^{\mathrm{sym}}$ with $E : \hat B^1 E = \mathbb E\big[\int_{\mathbb R^d}|D(\psi_E^\circ)|^2\big]$.
2. If the particles are balls, $I_n = B(x_n, r_n)$ with independent identically distributed random radii $r_n$, then

    $$
    \bar B^1 = \frac{d + 2}{2}\,\phi\,\mathrm{Id}, \qquad \phi = \lambda\,\mathbb E\big[|I_0|\big],
    $$

    where $\phi$ is the volume fraction of the particles and $\mathrm{Id}$ is the identity of $\mathbb M_0^{\mathrm{sym}}$.

## Depends on

- [Effective viscosity tensor of a suspension of rigid particles](effective-viscosity-tensor-of-a-rigid-suspension.md)
- [Einstein's formula with an interaction error under uniform separation](einstein-formula-error-under-uniform-separation.md)

## Proof depends on

- [Effective viscosity of a dilute suspension of rigid spheres](effective-viscosity-of-a-dilute-suspension-of-spheres.md)
- [Strain flow past a rigid ball in $\mathbb R^d$](einstein-coefficient-proof/strain-flow-past-a-rigid-ball.md)
- [Boundary-integral form of the first-order coefficient for balls](einstein-coefficient-proof/boundary-integral-form-of-the-first-order-coefficient-for-balls.md)

## Expansion

The source's proof in Section 2.6 (published memoir, pp. 41–42) runs through the pages in [Einstein coefficient proof](einstein-coefficient-proof/README.md). Clause 1 is the first of the three steps listed on the [boundary-integral page](einstein-coefficient-proof/boundary-integral-form-of-the-first-order-coefficient-for-balls.md), which the source states without argument (p. 41). For clause 2, that page writes $E : \bar B^1 E$ as $\tfrac12\lambda\,\mathbb E[r_n^d]$ times a boundary integral over the unit sphere, and the [strain flow past a rigid ball](einstein-coefficient-proof/strain-flow-past-a-rigid-ball.md) gives the field in that integral explicitly.

What remains is the computation that inserts this explicit field into the boundary integral and obtains $\tfrac{d+2}{2}\lambda\,\mathbb E[r_n^d]\,|B|\,|E|^2$; the source states its result after a direct computation it does not write (p. 42).

## Sources

- M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, Memoirs of the European Mathematical Society, EMS Press (2023), [doi:10.4171/MEMS/7](https://doi.org/10.4171/MEMS/7); read in [arXiv:2008.03837v3](https://arxiv.org/abs/2008.03837v3), Section 2.1, Proposition 2, Eqs. (2.6)–(2.8), with its proof in Section 2.6.
- M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, Memoirs of the European Mathematical Society 7, EMS Press (2023), [doi:10.4171/MEMS/7](https://doi.org/10.4171/MEMS/7), published memoir: Proposition 2.2 with Eqs. (2.6)–(2.8), p. 24, and its proof in Section 2.6, pp. 41–42.

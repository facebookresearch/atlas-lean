# Microscopic-height relaxation of Wigner log-characteristic polynomials

Start two ordered real Dyson Brownian motions $\lambda(t)$ and $\mu(t)$ with the same driving Brownian motions, as in Bourgade–Lopatto–Zeitouni, §4.1, equation (4.2). The initial data are the eigenvalues of a [real symmetric Wigner matrix](subexponential-wigner-matrix-family.md) and of a GOE matrix, respectively. Put $\varphi_N=\exp(C_0(\log\log N)^2)$ with the constant $C_0$ of their equation (2.6). For fixed $K>10$, $\varepsilon>0$ and $0<\kappa<2$, the following estimate holds uniformly in $N^{-1}<\eta<1$ and $\varphi_N^{-K}\le t\le 1$:

$$
\mathbb P\left(
\sup_{|E|<2-\kappa}\left|\sum_{j=1}^{N}\log(E+i\eta-\mu_j(t))
-\sum_{j=1}^{N}\log(E+i\eta-\lambda_j(t))\right|>(\log N)^{1/2+\varepsilon}
\right)=o(1).
$$

Both logarithms use the principal branch in the upper half-plane. The estimate compares the complex logarithms, not only their real parts. It concerns a positive imaginary height and does not assert an order-one comparison of the two real-axis fields at matched energies.

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)
- [Dyson Brownian motion stochastic differential equation](../spectral-laws-and-dyson-bm/dyson-brownian-motion-sde.md)

## Proof depends on

- [Eigenvalues of matrix Brownian motion follow Dyson Brownian motion](../spectral-laws-and-dyson-bm/dyson-brownian-motion-of-matrix-eigenvalues.md)
- [Hydrodynamic limit of Dyson Brownian motion](../spectral-laws-and-dyson-bm/dyson-hydrodynamic-limit-and-free-convolution.md)
- [Homogenization of coupled Dyson Brownian motion](../dyson-bm-bulk-and-edge-universality/dyson-bm-homogenization-and-fixed-energy-relaxation.md)

## Expansion

Isolate the characteristic-coordinate homogenization bound at the complex spectral parameter, Corollary A.4 on the initial log-characteristic field, and the short-range estimate (4.17)–(4.29) that reaches microscopic heights. State the needed rigidity and eigenvalue overcrowding bounds with their scales and probability errors.

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), (2.6), §4.1 (4.2), and §4.2, Proposition 4.3 and its proof, pp. 188–193. The domain above is the symmetric bulk domain specified in the introduction to §4.2.

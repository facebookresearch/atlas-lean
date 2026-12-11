# Microscopic-height relaxation of Wigner log-characteristic polynomials

Start two ordered real Ornstein–Uhlenbeck Dyson Brownian motions $\lambda(t)$ and $\mu(t)$ with the same independent standard Brownian drivers $B_i$. For either process $\xi=\lambda$ or $\xi=\mu$ and $t>0$, use the GOE normalization

$$
d\xi_i(t)=\sqrt{\frac{2}{N}}\,dB_i(t)+\left(\frac1N\sum_{j\ne i}\frac1{\xi_i(t)-\xi_j(t)}-\frac12\xi_i(t)\right)dt.
$$

The initial spectra are those of a [real symmetric Wigner matrix](subexponential-wigner-matrix-family.md) and a GOE matrix, respectively. At time zero use the ordered closed chamber, allowing repeated eigenvalues. The individual marginal processes are the ordered spectra of the corresponding matrix Ornstein–Uhlenbeck flows; the eigenvalue diffusion uses the noncolliding, positive-time solution from the closed chamber. Put $\varphi_N=\exp(C_0(\log\log N)^2)$ with the constant $C_0$ of Bourgade–Lopatto–Zeitouni, equation (2.6). For fixed $K>10$, $\varepsilon>0$ and $0<\kappa<2$, the following estimate holds uniformly in $N^{-1}<\eta<1$ and $\varphi_N^{-K}\le t\le 1$:

$$
\mathbb P\left(
\sup_{|E|<2-\kappa}\left|\sum_{j=1}^{N}\log(E+i\eta-\mu_j(t))
-\sum_{j=1}^{N}\log(E+i\eta-\lambda_j(t))\right|>(\log N)^{1/2+\varepsilon}
\right)=o(1).
$$

Both logarithms use the principal branch in the upper half-plane. The estimate compares the complex logarithms, not only their real parts. It concerns a positive imaginary height and does not assert an order-one comparison of the two real-axis fields at matched energies.

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)
- [Dyson Brownian motion stochastic differential equation](../../spectral-laws-and-dyson-bm/dyson-brownian-motion-sde.md)

## Proof depends on

- [Strong well-posedness and non-collision of Dyson Brownian motion](../../spectral-laws-and-dyson-bm/dyson-non-collision-and-matrix-brownian-motion.md)
- [Eigenvalues of matrix Brownian motion follow Dyson Brownian motion](../../spectral-laws-and-dyson-bm/dyson-brownian-motion-of-matrix-eigenvalues.md)
- [Homogenization of coupled Dyson Brownian motion](../../dyson-bm-bulk-and-edge-universality/dyson-bm-homogenization-and-fixed-energy-relaxation.md)

## Expansion

Isolate the characteristic-coordinate homogenization bound at the complex spectral parameter, Corollary A.4 on the initial log-characteristic field, and the short-range estimate (4.17)–(4.29) that reaches microscopic heights. Include the averaged and entrywise local laws and the rigidity estimate from Theorem 2.2, (2.7)–(2.9), in BLZ's variance normalization and height range, along with the overcrowding bounds.

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), (2.6)–(2.9), p. 175, and §4.1, (4.1), p. 185, for the matrix Ornstein–Uhlenbeck normalization; §4.2, Proposition 4.3, (4.14), pp. 188–193, for the comparison. The domain above is the symmetric bulk domain in the introduction to §4.2.
- P. Bourgade, *Extreme gaps between eigenvalues of Wigner matrices*, [author's copy](https://math.nyu.edu/~bourgade/papers/ExtremeGapUniversality.pdf), §2.1, (2.2) with $\beta=1$, for the standard-driver eigenvalue coefficient, and §3.1, Theorem 3.1, for bulk homogenization.

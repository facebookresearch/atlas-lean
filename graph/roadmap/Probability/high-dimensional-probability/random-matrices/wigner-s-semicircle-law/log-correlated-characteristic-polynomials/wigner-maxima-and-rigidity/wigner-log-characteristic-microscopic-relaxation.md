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
- [Eigenvalues of the matrix Ornstein–Uhlenbeck process follow Ornstein–Uhlenbeck Dyson Brownian motion](../../spectral-laws-and-dyson-bm/dyson-brownian-motion-of-matrix-ornstein-uhlenbeck-eigenvalues.md), for the Ornstein–Uhlenbeck form of the eigenvalue dynamics

## Expansion

- Define, for $z$ in the upper half-plane and $t\ge0$, $z_t=\tfrac12\bigl(e^{t/2}(z+\sqrt{z^2-4})+e^{-t/2}(z-\sqrt{z^2-4})\bigr)$, where $\sqrt{z^2-4}=\sqrt{z-2}\,\sqrt{z+2}$ with each factor on its principal branch, which is analytic off $[-2,2]$, asymptotic to $z$ at infinity and has positive imaginary part for $z$ in the upper half-plane (Bourgade, Lopatto and Zeitouni, 2025, (4.3), p. 185).
- Define, for real numbers $x_1,\dots,x_N$ and $z$ with $\operatorname{Im}z>0$, $L_N^{x}(z)=\sum_{k=1}^N\log(z-x_k)-N\int\log(z-\lambda)\,\rho_{\mathrm{sc}}(\lambda)\,d\lambda$, with $\rho_{\mathrm{sc}}$ the semicircle density (Bourgade, Lopatto and Zeitouni, 2025, (4.50), p. 194).
- Prove that for fixed $K>10$, $0<\kappa<2$, $z=E+i\eta$ with $\varphi_N^{100}/N<\eta<1$ and $\varphi_N^{-K}\le t\le1$, for every $D>0$ there is $C(D)$ such that, with probability at least $1-C(D)N^{-D}$, $\sup_{|E|<2-\kappa}\bigl|\sum_{k=1}^N\log\frac{z-\mu_k(t)}{z-\lambda_k(t)}-\sum_{k=1}^N\log\frac{z_t-\mu_k(0)}{z_t-\lambda_k(0)}\bigr|<1$ (used without proof in Bourgade, Lopatto and Zeitouni, 2025, (4.15), p. 188, citing P. Bourgade, *Extreme gaps between eigenvalues of Wigner matrices*, J. Eur. Math. Soc. 24 (2022), Proposition 2.11).
- Prove that for fixed $0<\kappa<2$ there is $C(\kappa)>0$ with $\operatorname{Im}z_t\ge C^{-1}t$ for $z=E+i\eta$, $|E|<2-\kappa$, $0<\eta<1$ and $0<t\le1$ (stated without proof in Bourgade, Lopatto and Zeitouni, 2025, proof of Proposition 4.3, p. 188).
- Prove that for the spectrum $\lambda$ of an $N\times N$ Wigner matrix, fixed $0<\kappa<2$ and fixed $C_1>10$, there is $c(C_1,\kappa)>0$ such that for every $N\ge1$ and $u\in[1,c(\log N)^{3/4}]$, $\mathbb P\bigl(\sup_{|E|<2-\kappa,\ \eta\in[\varphi_N^{-C_1},1]}|L_N^{\lambda}(E+i\eta)|>u\bigr)\le c^{-1}\exp\bigl(c^{-1}(\log\log N)^2-c(u/\log\log N)^{4/3}\bigr)$; the source writes $\log_2N$ for $\log\log N$ (Bourgade, Lopatto and Zeitouni, 2025, Corollary A.4(i), p. 217).
- Prove that for fixed $K>10$, $\varepsilon>0$, $0<\kappa<2$, $z=E+i\eta$ with $\varphi_N^{100}/N<\eta<1$ and $\varphi_N^{-K}\le t\le1$, with probability $1-o(1)$, $\sup_{|E|<2-\kappa}\bigl|\sum_{k=1}^N\log(z-\mu_k(t))-\sum_{k=1}^N\log(z-\lambda_k(t))\bigr|<(\log N)^{\varepsilon}$ (Bourgade, Lopatto and Zeitouni, 2025, (4.16), p. 188).

Isolate the characteristic-coordinate homogenization bound (4.15), p. 188, which Bourgade–Lopatto–Zeitouni obtain by integrating Proposition 2.11 of Bourgade's *Extreme gaps between eigenvalues of Wigner matrices* over its parameter, Corollary A.4, p. 217, on the initial log-characteristic field, and the short-range estimate (4.17)–(4.29), pp. 189–191, that reaches microscopic heights. Record the eigenvalue relaxation of Proposition 4.1, (4.4), p. 186, used in that proof on pp. 191–192; Bourgade–Lopatto–Zeitouni derive it from Bourgade's homogenization theorem and his bound on $\bar u_k$ (Theorem 3.1 and Lemma 3.4 there; (4.5)–(4.7)), which rest on the rigidity estimate (2.9) (Remark 4.2, p. 188). Include the averaged and entrywise local laws and the rigidity estimate from Theorem 2.2, (2.7)–(2.9), in BLZ's variance normalization and height range, along with the overcrowding bounds of Theorem 2.7, p. 177. The Ornstein–Uhlenbeck form of the eigenvalue dynamics, with non-collision at positive times, is on the [page on the matrix Ornstein–Uhlenbeck process](../../spectral-laws-and-dyson-bm/dyson-brownian-motion-of-matrix-ornstein-uhlenbeck-eigenvalues.md).

## Remarks

For the homogenization theorem of Bourgade–Erdős–Yau–Yin for generalized Wigner initial data, see [Homogenization of coupled Dyson Brownian motion](../../dyson-bm-bulk-and-edge-universality/dyson-bm-homogenization-and-fixed-energy-relaxation.md).

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), (2.6)–(2.9), p. 175, and §4.1, (4.1), p. 185, for the matrix Ornstein–Uhlenbeck normalization; §4.2, Proposition 4.3, (4.14), pp. 188–193, for the comparison. The domain above is the symmetric bulk domain in the introduction to §4.2.
- P. Bourgade, *Extreme gaps between eigenvalues of Wigner matrices*, J. Eur. Math. Soc. 24 (2022), 2823–2873, [DOI](https://doi.org/10.4171/JEMS/1141), read in the [author's copy](https://math.nyu.edu/~bourgade/papers/ExtremeGapUniversality.pdf): §2.1, (2.2) with $\beta=1$, p. 8, for the standard-driver eigenvalue coefficient; Proposition 2.11, p. 14; and §3.1, Theorem 3.1 and Lemma 3.4, p. 15, for bulk homogenization.

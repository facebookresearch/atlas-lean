# Hawking temperature of a Schwarzschild black hole

For a Schwarzschild black hole of mass $M > 0$ with surface gravity $\kappa = 1/(4M)$, the Planck occupation spectrum $(e^{2\pi\omega/\kappa} - 1)^{-1}$ matches a thermal Bose–Einstein occupation $(e^{\omega/T} - 1)^{-1}$ at temperature $T > 0$ if and only if $T = T_H(M) = 1/(8\pi M)$.

Work in geometric/natural units $G = c = \hbar = k_B = 1$. Fix a Schwarzschild mass $M > 0$, an outgoing mode frequency $\omega > 0$, and a temperature $T > 0$, and let $\kappa = 1/(4M)$ be the [surface gravity](rindler-limit-near-the-schwarzschild-horizon.md) of the Schwarzschild horizon. Then

$$
\frac{1}{e^{2\pi\omega/\kappa} - 1} = \frac{1}{e^{\omega/T} - 1} \iff T = \frac{1}{8\pi M} .
$$

In particular, $T_H(M) = \kappa/(2\pi) = 1/(8\pi M) > 0$.

## Depends on

- [Rindler limit near the Schwarzschild horizon](rindler-limit-near-the-schwarzschild-horizon.md): the Schwarzschild surface gravity $\kappa = 1/(4M)$

## Proof depends on

- [Rindler limit near the Schwarzschild horizon](rindler-limit-near-the-schwarzschild-horizon.md): evaluation of $\kappa = 1/(4M)$

## Expansion

Since $x \mapsto (e^x - 1)^{-1}$ is strictly decreasing on $(0, \infty)$, equality holds if and only if $2\pi\omega/\kappa = \omega/T$. Dividing by $\omega > 0$ and substituting $\kappa = 1/(4M)$ yields $T = \kappa/(2\pi) = 1/(8\pi M) > 0$, which coincides numerically with the reciprocal of the [regular Euclidean period](euclidean-schwarzschild-periodicity.md) $\beta = 8\pi M$.

## Sources

- S. W. Hawking, "Black hole explosions?", *Nature* 248 (1974), 30–31. [doi:10.1038/248030a0](https://doi.org/10.1038/248030a0)
- S. W. Hawking, "Particle creation by black holes", *Communications in Mathematical Physics* 43 (1975), 199–220. [doi:10.1007/BF02345020](https://doi.org/10.1007/BF02345020)
- G. W. Gibbons and S. W. Hawking, "Action integrals and partition functions in quantum gravity", *Physical Review D* 15 (1977), 2752–2756. [doi:10.1103/PhysRevD.15.2752](https://doi.org/10.1103/PhysRevD.15.2752)
- D. Harlow, "Jerusalem lectures on black holes and quantum information", *Reviews of Modern Physics* 88 (2016), 015002; [arXiv:1409.1231v5](https://arxiv.org/abs/1409.1231v5), §§4.1–4.2. [doi:10.1103/RevModPhys.88.015002](https://doi.org/10.1103/RevModPhys.88.015002)

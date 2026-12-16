# Finite classical Coulomb jellium energy

Let $N$ be a positive integer, let $\Omega\subset\mathbb R^3$ be a bounded measurable region of volume $N$, and let $x_1,\ldots,x_N$ be distinct points of $\mathbb R^3$. With unit point charges, a background of density $-1$ on $\Omega$, and no kinetic energy, define

$$
E_{\mathrm{Jel}}(\Omega;x_1,\ldots,x_N)
=\sum_{1\le i<j\le N}\frac1{|x_i-x_j|}
 -\sum_{i=1}^N\int_\Omega\frac{dy}{|x_i-y|}
 +\frac12\int_\Omega\int_\Omega\frac{dy\,dz}{|y-z|}.
$$

Here $|\cdot|$ is the Euclidean norm and all integrals are with respect to Lebesgue measure. The first term does not include point self-interactions. The other terms are, respectively, the interaction of the points with the background and the self-energy of the background.

## Expansion

Statement prerequisites:

- Euclidean distance and the Lebesgue integral on $\mathbb R^3$.

Proof prerequisites:

- Local integrability of $x\mapsto |x|^{-1}$ in three dimensions for finite integrals over a bounded region.

## Sources

- Mathieu Lewin, Elliott H. Lieb and Robert Seiringer, *Floating Wigner crystal with no boundary charge fluctuations*, Phys. Rev. B **100** (2019), 035127, §II, equation (1), <https://doi.org/10.1103/PhysRevB.100.035127>.
- Xavier Blanc and Mathieu Lewin, *The crystallization conjecture: a review*, EMS Surv. Math. Sci. **2** (2015), 255–306, §2.6, equation (36), <https://doi.org/10.4171/EMSS/13>.

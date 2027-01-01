# Lieb–Yau relativistic stability of matter theorem

With relativistic electron kinetic energy, Coulomb matter is stable whenever the fine-structure constant is small enough and every nucleus satisfies $Z_k\alpha\le2/\pi$; if $Z\alpha > 2/\pi$, already one electron and one nucleus of charge $Z$ have energy unbounded below.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$, in which the speed of light is $c=1/\alpha$, with $\alpha > 0$ the fine-structure constant. The relativistic kinetic energy of one electron is $T=\sqrt{-c^2\Delta+c^4}-c^2$, and its massless version is $T_0=c\sqrt{-\Delta}$, both defined by Fourier multiplication. Take $q\ge1$ spin states ($q=2$ for real electrons). For $N,K\ge1$, charges $Z_k > 0$ and distinct positions $R_k$, let $V_c$ be the full Coulomb energy (electron–electron, electron–nucleus and nucleus–nucleus terms) and

$$H^{\mathrm{rel}}_N=\sum_{i=1}^{N}T_i+V_c,\qquad H^{0}_N=\sum_{i=1}^{N}T_{0,i}+V_c=\frac1\alpha\Big(\sum_{i=1}^N\sqrt{-\Delta_i}+\alpha V_c\Big),$$

as quadratic forms on $L^2_{\mathrm{as}}((\mathbb R^3\times\{1,\dots,q\})^N)$ with clamped nuclei. The Coulomb part is that of the linked clamped-nuclei electronic Hamiltonian, generalized from integer charges and two spin states to real charges $Z_k>0$ and $q$ spin states, with the nuclear repulsion included as that page allows; the kinetic energy is replaced by $T$ or $T_0$.

Theorem.

1. (Stability.) If $\alpha < 1/(47q)$ and $Z_k\alpha\le2/\pi$ for all $k$, then $H^0_N\ge0$ for all $N$, $K$ and positions, and therefore $H^{\mathrm{rel}}_N\ge H^0_N-Nc^2\ge-Nc^2$. For $q=2$ the condition reads $\alpha < 1/94$.
2. (Instability.) If $K=1$ and $Z_1\alpha > 2/\pi$, then already for $N=1$ both $H^{0}_1$ and $H^{\mathrm{rel}}_1$ are unbounded below.

## Context

Graduate/research. Massless relativistic kinetic energy scales like Coulomb energy, so the infimum of the energy over the electronic states and the nuclear positions together is either nonnegative or $-\infty$ (with several fixed nuclei, a dilation also changes the positions). The threshold $2/\pi$ is the sharp constant of the [Kato–Herbst inequality](../../../Analysis/operator-theory/kato-herbst-relativistic-coulomb-inequality.md) $\int|\xi||\hat f(\xi)|^2d\xi\ge\frac2\pi\int|f|^2/|x|$: the one-body form $\sqrt{-\Delta}-\lambda/|x|$ is nonnegative for $\lambda\le2/\pi$, and for $\lambda > 2/\pi$ it takes a negative value, which scaling makes unbounded below. Lieb and Yau also showed that there is a critical $\alpha_c\le128/(15\pi)$ such that relativistic matter is unstable for $\alpha > \alpha_c$ and all positive nuclear charges once the number of nuclei is large enough (abstract of their paper). Lieb and Seiringer present relativistic stability in Chapter 8.

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)

## Proof depends on

- [Kato–Herbst sharp relativistic Coulomb inequality](../../../Analysis/operator-theory/kato-herbst-relativistic-coulomb-inequality.md)

## Expansion

Part 2 follows from the Kato–Herbst inequality and its sharpness: take one electron with a trial function on which $\sqrt{-\Delta}-Z_1\alpha/|x|$ is negative and concentrate it at the nucleus by scaling; for the massive operator, $T\le T_0$ and the scaled trial functions have kinetic energy of the same order as their Coulomb energy. Part 1 combines three inputs: an electrostatic inequality that bounds the whole Coulomb energy $V_c$, including the electron–electron repulsion, from below by one-body terms localized in the Voronoi cells of the nuclei, the Kato–Herbst inequality applied in each cell near its nucleus, and a relativistic kinetic energy inequality for fermions away from the nuclei; the bound $T\ge T_0-c^2$ gives the massive case. Missing prerequisites: the Voronoi-cell electrostatic inequality for point charges (the whole Coulomb energy, with the electron–electron repulsion, bounded below in terms of the nearest-nucleus distance of each electron), and a relativistic Lieb–Thirring-type kinetic energy inequality for antisymmetric wavefunctions with $\sqrt{-\Delta}$ kinetic energy.

## Sources

- Elliott H. Lieb and Horng-Tzer Yau, *The stability and instability of relativistic matter*, Communications in Mathematical Physics 118 (1988), no. 2, 177–213; the abstract states the stability condition $z\alpha\le2/\pi$, $\alpha < 1/(47q)$, the one-electron instability for $z\alpha > 2/\pi$ and the bound $\alpha_c\le128/(15\pi)$. <https://doi.org/10.1007/bf01218577>
- Elliott H. Lieb and Robert Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2009, Chapter 8 (Stability of Relativistic Matter, pp. 139–163). <https://doi.org/10.1017/cbo9780511819681>

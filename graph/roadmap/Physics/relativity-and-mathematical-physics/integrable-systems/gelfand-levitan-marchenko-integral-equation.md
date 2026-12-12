# Gel'fand–Levitan–Marchenko inverse scattering theorem

For Faddeev-class potentials on $\mathbb{R}$, the right scattering data uniquely determine the potential $u$ through the linear Gel'fand–Levitan–Marchenko Fredholm integral equation and $u(x) = -2\frac{d}{dx} K(x, x)$.

Let $u \in L^1_1(\mathbb{R})$ be a real-valued Faddeev-class potential with right scattering data $\mathcal{S}(u) = (r_+(k);\, \{\kappa_j, c_j\}_{j=1}^N)$, where $\kappa_1 > \dots > \kappa_N > 0$ and $c_j > 0$. Define the **Marchenko kernel** $F : \mathbb{R} \to \mathbb{R}$ by

$$
F(y) = \frac{1}{2\pi} \int_{-\infty}^{\infty} r_+(k)\, e^{iky}\, dk + \sum_{j=1}^N c_j\, e^{-\kappa_j y}.
$$

The Jost solution $f_+(x, k)$ admits the Levin transformation-operator representation

$$
f_+(x, k) = e^{ikx} + \int_x^\infty K(x, y)\, e^{iky}\, dy,
$$

where the real kernel $K(x, y)$ ($y \ge x$) is independent of $k$.

**Theorem (Marchenko 1955; Faddeev 1964; Deift–Trubowitz 1979).**

1. **Marchenko integral equation:** For every $x \in \mathbb{R}$ and $y \ge x$, the transformation kernel $K(x, y)$ satisfies the linear **Gel'fand–Levitan–Marchenko (GLM) equation**

$$
K(x, y) + F(x + y) + \int_x^\infty K(x, z)\, F(z + y)\, dz = 0.
$$

2. **Unique solvability and potential recovery:** For each fixed $x \in \mathbb{R}$, the integral operator $(T_x g)(y) = \int_x^\infty g(z) F(z + y)\,dz$ is compact on $L^2(x, \infty)$ and $I + T_x$ is invertible (with trivial kernel), so the GLM equation determines $K(x, \cdot)$ uniquely from $F$. The potential $u$ is recovered uniquely from the diagonal of $K$ by

$$
u(x) = -2\frac{d}{dx} K(x, x).
$$

## Depends on

- [Jost solutions and scattering data for 1D Schrödinger operators](jost-solutions-and-scattering-data-for-1d-schrodinger.md)

## Proof depends on

- [Jost solutions and scattering data for 1D Schrödinger operators](jost-solutions-and-scattering-data-for-1d-schrodinger.md)

## Sources

- P. Deift and E. Trubowitz, "Inverse scattering on the line", *Communications on Pure and Applied Mathematics* 32 (1979), 121–251. https://doi.org/10.1002/cpa.3160320202, §3 and §4, Theorem 1 (derivation, unique solvability, and characterization of the Marchenko equation).
- M. J. Ablowitz and H. Segur, *Solitons and the Inverse Scattering Transform*, SIAM Studies in Applied Mathematics 4, SIAM, 1981. https://doi.org/10.1137/1.9781611970883, Chapter 1, §1.3 (Gel'fand–Levitan–Marchenko inverse scattering method).

# Inverse scattering transform and N-soliton solutions of KdV

Along a rapidly decaying KdV flow, the Schrödinger scattering data evolve linearly with constant discrete eigenvalues, and reflectionless data solve the GLM equation in closed determinant form to yield exact $N$-soliton solutions.

Let $u(x, t)$ be a real-valued Schwartz-class solution of the Korteweg–de Vries equation $u_t - 6 u u_x + u_{xxx} = 0$ on $\mathbb{R} \times \mathbb{R}$, and let $\mathcal{S}(u(\cdot, t))$ denote the right scattering data $(r_+(k, t);\, \{\kappa_j(t), c_j(t)\}_{j=1}^N)$ of $L(t) = -\partial_x^2 + u(\cdot, t)$.

**Theorem (Gardner–Greene–Kruskal–Miura 1967, 1974).**

1. **Linearized time evolution of scattering data:** The number $N$ of bound states and their discrete eigenvalues $-\kappa_j^2$ ($\kappa_j > 0$) are constant in $t$, while the reflection coefficient and norming constants evolve explicitly by

$$
r_+(k, t) = r_+(k, 0)\, e^{8 i k^3 t}, \qquad c_j(t) = c_j(0)\, e^{8 \kappa_j^3 t} \qquad (k \in \mathbb{R},\; j = 1, \dots, N).
$$

Reconstructing $u(x, t) = -2\partial_x K(x, x; t)$ from the Marchenko kernel $F(y, t)$ via the GLM equation therefore solves the initial-value problem for KdV.
2. **Exact $N$-soliton determinant formula:** For reflectionless initial data ($r_+(k, 0) \equiv 0$) with $N \ge 1$ distinct parameters $\kappa_1 > \dots > \kappa_N > 0$ and $c_j(0) > 0$, the GLM kernel $F(y, t) = \sum_{j=1}^N c_j(t) e^{-\kappa_j y}$ has finite rank $N$, reducing the GLM integral equation to an $N \times N$ linear system and giving the closed-form **$N$-soliton solution**

$$
u(x, t) = -2 \frac{\partial^2}{\partial x^2} \log \det\!\left(I_N + M(x, t)\right), \qquad M_{jl}(x, t) = \frac{c_j(t)}{\kappa_j + \kappa_l}\, e^{-(\kappa_j + \kappa_l) x}.
$$

For $N = 1$ with $c_1(0) = 2\kappa e^{2\kappa x_0}$, this yields the single traveling soliton

$$
u(x, t) = -2\kappa^2 \operatorname{sech}^2\!\left(\kappa(x - 4\kappa^2 t - x_0)\right),
$$

propagating to the right at speed $4\kappa^2$ proportional to its amplitude.

## Depends on

- [KdV Lax pair and Magri bi-Hamiltonian hierarchy](kdv-lax-pair-and-gardner-bi-hamiltonian-structure.md)
- [Gel'fand–Levitan–Marchenko inverse scattering theorem](gelfand-levitan-marchenko-integral-equation.md)

## Proof depends on

- [KdV Lax pair and Magri bi-Hamiltonian hierarchy](kdv-lax-pair-and-gardner-bi-hamiltonian-structure.md)
- [Gel'fand–Levitan–Marchenko inverse scattering theorem](gelfand-levitan-marchenko-integral-equation.md)

## Sources

- C. S. Gardner, J. M. Greene, M. D. Kruskal and R. M. Miura, "Method for solving the Korteweg–de Vries equation", *Physical Review Letters* 19 (1967), 1095–1097. https://doi.org/10.1103/PhysRevLett.19.1095, eqs. (8)–(12) (discovery of the inverse scattering transform for KdV).
- C. S. Gardner, J. M. Greene, M. D. Kruskal and R. M. Miura, "Korteweg–de Vries equation and generalizations. VI. Methods for exact solution", *Communications on Pure and Applied Mathematics* 27 (1974), 97–133. https://doi.org/10.1002/cpa.3160270108, §§3–4 (proof of linear evolution of scattering data and explicit $N$-soliton determinant formula).
- M. J. Ablowitz and H. Segur, *Solitons and the Inverse Scattering Transform*, SIAM Studies in Applied Mathematics 4, SIAM, 1981. https://doi.org/10.1137/1.9781611970883, Chapter 1, §1.4 (KdV inverse scattering transform and $N$-soliton asymptotic phase shifts).

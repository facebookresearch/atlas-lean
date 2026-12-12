# Existence and uniqueness of the quasistatic EEG potential up to reference

For any uniformly elliptic bounded Lipschitz head conductor and square-integrable primary current, the weak Neumann EEG forward problem has a unique $H^1$ electric potential up to an additive constant reference potential.

**Theorem.** Let $\Omega \subset \mathbb{R}^3$ be a bounded connected open set with Lipschitz boundary $\partial\Omega$, let $\sigma \in L^\infty(\Omega)$ satisfy $0 < \sigma_{\min} \le \sigma(x) \le \sigma_{\max} < \infty$ a.e., and let $J^p \in L^2(\Omega; \mathbb{R}^3)$. Consider the weak Neumann problem of finding $V \in H^1(\Omega)$ such that

$$
\int_{\Omega} \sigma(x)\,\nabla V(x) \cdot \nabla \varphi(x)\,dx = \int_{\Omega} J^p(x) \cdot \nabla \varphi(x)\,dx \qquad \text{for all } \varphi \in H^1(\Omega).
$$

Then:

1. There exists a unique weak solution $V \in \dot{H}^1(\Omega) = \{v \in H^1(\Omega) : \int_{\Omega} v\,dx = 0\}$ (average-reference gauge), and every weak solution differs from $V$ by a constant $c \in \mathbb{R}$.

2. The solution map $J^p \mapsto V$ is a bounded linear operator from $L^2(\Omega; \mathbb{R}^3)$ to $H^1(\Omega)$ satisfying $\|\nabla V\|_{L^2(\Omega)} \le \sigma_{\min}^{-1} \|J^p\|_{L^2(\Omega)}$.

**Proof sketch.** The compatibility condition at $\varphi \equiv 1$ holds automatically because $\nabla 1 = 0$ annihilates both sides. On the closed subspace $\dot{H}^1(\Omega) = \{v \in H^1(\Omega) : \int_{\Omega} v = 0\}$, the Poincaré–Wirtinger inequality makes the symmetric bilinear form $a(u, v) = \int_{\Omega} \sigma \nabla u \cdot \nabla v\,dx$ bounded and coercive, while $\ell(\varphi) = \int_{\Omega} J^p \cdot \nabla\varphi\,dx$ is a bounded linear functional. The Lax–Milgram (Riesz representation) theorem yields a unique $V \in \dot{H}^1(\Omega)$, and testing with $\varphi = V$ gives $\sigma_{\min}\|\nabla V\|_{L^2}^2 \le \|J^p\|_{L^2}\|\nabla V\|_{L^2}$.

## Depends on

- [Quasistatic Maxwell volume-conductor model for EEG and MEG](quasistatic-maxwell-volume-conductor-model.md)

## Proof depends on

- [Quasistatic Maxwell volume-conductor model for EEG and MEG](quasistatic-maxwell-volume-conductor-model.md)

## Sources

- G. Dassios and A. S. Fokas, *Electroencephalography and Magnetoencephalography: An Analytical-Numerical Approach*, de Gruyter, 2020, Chapter 2, [doi:10.1515/9783110547535](https://doi.org/10.1515/9783110547535).
- L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010, Section 6.2, Theorem 1.
- M. Hämäläinen et al., "Magnetoencephalography — theory, instrumentation, and applications", *Reviews of Modern Physics* 65(2) (1993), 413–497, Section IV.A, [doi:10.1103/RevModPhys.65.413](https://doi.org/10.1103/RevModPhys.65.413).

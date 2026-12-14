# Linearized Boltzmann operator, kernel, and Grad coercivity

Linearizing the Boltzmann collision operator around a global Maxwellian $M$ produces a symmetric nonnegative operator $L$ on $L^2(M\,dv)$ whose kernel is the 5-dimensional space of collision invariants and which has a spectral gap for hard cutoff potentials.

Let $M(v) = (2\pi)^{-3/2} e^{-|v|^2/2}$ be the standard centered unit-temperature Maxwellian on $\mathbb{R}^3$, and let $Q(f, g)$ be the symmetrized bilinear elastic Boltzmann collision operator with kernel $B(|v - v_*|, \cos\theta) > 0$ almost everywhere satisfying Grad's angular cutoff and hard-potential bounds ($\gamma \in [0, 1]$, with $\gamma = 0$ Maxwell molecules and $\gamma = 1$ hard spheres):

$$
c_0 |v - v_*|^\gamma \le \int_{\mathbb{S}^2} B\big(|v - v_*|, \cos\theta\big)\, d\sigma \le C_0 (1 + |v - v_*|)^\gamma.
$$

Define the *linearized Boltzmann collision operator* on $L^2(\mathbb{R}^3, M\, dv)$ by

$$
(L g)(v) = -\frac{2}{M(v)}\, Q(M, M g)(v) = \int_{\mathbb{R}^3} \int_{\mathbb{S}^2} B\big(|v - v_*|, \cos\theta\big)\, \big(g + g_* - g' - g'_*\big)\, M(v_*)\, d\sigma\, dv_*.
$$

**Theorem (Hilbert, 1912; Grad, 1963).**

1. (Symmetry and nonnegativity.) On its natural domain $D(L) = \{g \in L^2(M\, dv) : (1 + |v|)^\gamma g \in L^2(M\, dv)\}$, $L$ is unbounded (for $\gamma > 0$), densely defined, self-adjoint, and nonnegative:

$$
\langle L g, g \rangle_{L^2(M)} = \frac{1}{4} \iiint B\, (g + g_* - g' - g'_*)^2\, M(v) M(v_*)\, d\sigma\, dv_*\, dv \ge 0.
$$

2. (Five-dimensional hydrodynamic nullspace.) $\ker L$ coincides exactly with the five-dimensional space of collision invariants:

$$
\ker L = \operatorname{span}\{1,\; v_1,\; v_2,\; v_3,\; |v|^2\}.
$$

3. (Grad decomposition and spectral gap.) $L = \nu(v) I - K$ where the collision frequency satisfies $c_1(1 + |v|)^\gamma \le \nu(v) \le C_1(1 + |v|)^\gamma$ and $K$ is a compact operator on $L^2(M\, dv)$. Consequently, $L$ satisfies the coercivity estimate (spectral gap $\lambda_0 > 0$) on $(\ker L)^\perp$:

$$
\langle L g, g \rangle_{L^2(M)} \ge \lambda_0 \int_{\mathbb{R}^3} (1 + |v|)^\gamma\, |g(v)|^2\, M(v)\, dv
\qquad \text{for all } g \in D(L) \cap (\ker L)^\perp,
$$

and $L$ is invertible on $(\ker L)^\perp$ by the Fredholm alternative.

## Depends on

- [Classification of elastic binary collision invariants](classification-of-elastic-collision-invariants.md): classification of elastic collision invariants identifying $\ker L$
- [Elastic Boltzmann collision operator](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/elastic-boltzmann-collision-operator.md): elastic Boltzmann collision operator and cutoff kernel $B$
- [Boltzmann's H-theorem for the spatially homogeneous equation](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/boltzmann-h-theorem.md): weak form and microreversibility symmetries of $Q$

## Proof depends on

- [Classification of elastic binary collision invariants](classification-of-elastic-collision-invariants.md): nullspace characterization $\langle Lg, g\rangle = 0 \iff g \in \ker L$
- [Boltzmann's H-theorem for the spatially homogeneous equation](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/boltzmann-h-theorem.md): four-fold symmetrization identity for the bilinear collision integral

## Sources

- H. Grad, "Asymptotic theory of the Boltzmann equation, II", in *Rarefied Gas Dynamics*, Vol. I, Academic Press, 1963, pp. 26–59.
- C. Cercignani, *The Boltzmann Equation and Its Applications*, Springer, 1988, Chapter IV, §§3–4, [doi:10.1007/978-1-4612-1039-9](https://doi.org/10.1007/978-1-4612-1039-9).
- L. Saint-Raymond, *Hydrodynamic Limits of the Boltzmann Equation*, Lecture Notes in Mathematics 1971, Springer, 2009, Theorem 1.2.1, [doi:10.1007/978-3-540-92847-8](https://doi.org/10.1007/978-3-540-92847-8).

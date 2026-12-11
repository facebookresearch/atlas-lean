# Helmholtz–Kirchhoff boundary integral representation for exterior acoustic radiation

Every radiating $C^2$ solution $p$ of $(\Delta + k^2)p = 0$ outside a bounded smooth obstacle $\Omega \subset \mathbb{R}^3$ is reconstructed solely from its boundary pressure and normal derivative on $\partial\Omega$ via the Helmholtz–Kirchhoff surface integral against the outgoing Green's function $G_k$.

**Theorem (Helmholtz–Kirchhoff).** Let $k > 0$, let $\Omega \subset \mathbb{R}^3$ be a bounded open domain with $C^2$ boundary $\partial\Omega$ and unit normal $\mathbf{n}$ pointing into the exterior domain $\Omega_+ = \mathbb{R}^3 \setminus \overline{\Omega}$, and let $p \in C^2(\Omega_+) \cap C^1(\overline{\Omega_+})$ solve the homogeneous Helmholtz equation $(\Delta + k^2)p = 0$ on $\Omega_+$ subject to the three-dimensional Sommerfeld radiation condition

$$
\lim_{r \to \infty} r\left(\frac{\partial p}{\partial r} - ik p\right) = 0 \qquad (\text{uniformly in } \hat{\mathbf{x}} \in S^2).
$$

Then with the outgoing Green's function $G_k(\mathbf{x}, \mathbf{y}) = e^{ik r}/(4\pi r)$ ($r = |\mathbf{x}-\mathbf{y}|$), the exterior field satisfies the **Helmholtz–Kirchhoff integral representation**

$$
\iint_{\partial\Omega} \left(p(\mathbf{y})\frac{\partial G_k(\mathbf{x}, \mathbf{y})}{\partial n_{\mathbf{y}}} - G_k(\mathbf{x}, \mathbf{y})\frac{\partial p}{\partial n_{\mathbf{y}}}(\mathbf{y})\right)dS_{\mathbf{y}} = \begin{cases} p(\mathbf{x}) & \text{if } \mathbf{x} \in \Omega_+, \\ 0 & \text{if } \mathbf{x} \in \Omega. \end{cases}
$$

(Note the sign convention: here $\mathbf{n}$ points out of $\Omega$ into $\Omega_+$; if instead $\mathbf{n}_{\mathrm{ext}} = -\mathbf{n}$ points out of $\Omega_+$ into $\Omega$, the signs of both boundary terms reverse.)

## Context

Mathematical realization of Huygens' principle for monochromatic acoustic and scalar waves, expressing any exterior radiated field as a superposition of boundary monopole ($G_k$) and dipole ($\partial_n G_k$) layers.

## Depends on

- [Outgoing three-dimensional Helmholtz Green's function and Sommerfeld radiation condition](outgoing-helmholtz-greens-function-and-sommerfeld-condition.md)

## Proof depends on

- [Outgoing three-dimensional Helmholtz Green's function and Sommerfeld radiation condition](outgoing-helmholtz-greens-function-and-sommerfeld-condition.md)

## Expansion

Fix $\mathbf{x} \in \Omega_+$ and apply Green's second identity to $p$ and $G_k(\mathbf{x}, \cdot)$ on the punctured exterior domain $B_R(0) \setminus (\overline{\Omega} \cup B_\varepsilon(\mathbf{x}))$ for small $\varepsilon > 0$ and large $R > 0$. Both functions satisfy $(\Delta + k^2)u = 0$, so the volume integral vanishes. As $\varepsilon \to 0^+$, the small sphere around $\mathbf{x}$ yields $-p(\mathbf{x})$; as $R \to \infty$, rewriting the integrand via $\partial_r - ik$ and using the Sommerfeld condition plus $|p| = O(R^{-1})$ (from Rellich's $L^2$-sphere bound) drives the outer-sphere integral to $0$. For $\mathbf{x} \in \Omega$, no singularity lies in $\Omega_+$, so the integral equals $0$.

## Sources

- D. Colton and R. Kress, *Inverse Acoustic and Electromagnetic Scattering Theory*, 4th ed. (Springer, 2019), Theorem 2.5, pp. 23–25, [doi.org](https://doi.org/10.1007/978-3-030-30351-8).
- A. D. Pierce, *Acoustics: An Introduction to Its Physical Principles and Applications*, 3rd ed. (Springer, 2019), Section 4-6, [doi.org](https://doi.org/10.1007/978-3-030-11214-1).

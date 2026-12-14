# Kac–Rice formula for critical points on spheres

For a centred Gaussian field $f$ on the unit sphere $S^{N-1}$ satisfying the non-degeneracy and regularity conditions below, the Kac–Rice formula expresses the expected number of critical points of index $k$ with value in a Borel set as a surface integral of the conditional expectation of $|\det \nabla^2 f|$.

Let $N \ge 2$ and let $f$ be a centred Gaussian field on the unit sphere $S^{N-1}$. Let $\nabla^2 f$ be the covariant Hessian of $f$ on $S^{N-1}$, fix an orthonormal frame field $(E_i)_{1 \le i < N}$ on $S^{N-1}$, write $\varphi_\sigma$ for the density of the gradient vector $(E_i f(\sigma))_{1 \le i < N}$, write $\det \nabla^2 f(\sigma)$ for the determinant of the matrix $(\nabla^2 f(E_i, E_j)(\sigma))_{1 \le i, j < N}$, and write $i(\cdot)$ for the index. Let $\mathcal{A} = (U_\alpha, \Psi_\alpha)_{\alpha \in I}$ be a finite atlas on $S^{N-1}$, and set $f^\alpha := f \circ \Psi_\alpha^{-1} : \Psi_\alpha(U_\alpha) \subset \mathbb{R}^{N-1} \to \mathbb{R}$, $f^\alpha_i := \partial f^\alpha / \partial x_i$ and $f^\alpha_{ij} := \partial^2 f^\alpha / \partial x_i \partial x_j$. Assume that for all $\alpha \in I$ and all $x, y \in \Psi_\alpha(U_\alpha)$ the joint distribution of $(f^\alpha_i(x), f^\alpha_{ij}(x))_{1 \le i \le j < N}$ is non-degenerate, and

$$
\max_{i, j} \Bigl(\operatorname{Var}\bigl(f^\alpha_{ij}(x)\bigr) + \operatorname{Var}\bigl(f^\alpha_{ij}(y)\bigr) - 2 \operatorname{Cov}\bigl(f^\alpha_{ij}(x), f^\alpha_{ij}(y)\bigr)\Bigr) \le K_\alpha \bigl|\ln |x - y|\bigr|^{-1-\beta}
$$

for some $\beta > 0$ and $K_\alpha > 0$.

**Lemma (Auffinger–Ben Arous–Černý, 2013, Lemma 3.1).** For a Borel set $B \subset \mathbb{R}$ and $k \in \{0, 1, \dots, N - 1\}$, let

$$
\operatorname{Crt}^f_{N, k}(B) := \sum_{\sigma :\, \nabla f(\sigma) = 0} \mathbf{1}\bigl\{i(\nabla^2 f(\sigma)) = k,\ f(\sigma) \in B\bigr\}.
$$

Then, with $d\sigma$ the usual surface measure on $S^{N-1}$,

$$
\mathbb{E}\bigl[\operatorname{Crt}^f_{N, k}(B)\bigr]
= \int_{S^{N-1}} \mathbb{E}\Bigl[\bigl|\det \nabla^2 f(\sigma)\bigr|\, \mathbf{1}\bigl\{f(\sigma) \in B,\ i(\nabla^2 f(\sigma)) = k\bigr\} \;\Big|\; \nabla f(\sigma) = 0\Bigr]\, \varphi_\sigma(0)\, d\sigma.
$$

## Depends on

- [Riemannian gradient and Hessian on the sphere](riemannian-gradient-and-hessian-on-the-sphere.md): Riemannian gradient $\nabla_{\mathbb{S}} H$ and Hessian $\nabla_{\mathbb{S}}^2 H$ on $S^{N-1}(r)$

## Proof depends on

- [Riemannian gradient and Hessian on the sphere](riemannian-gradient-and-hessian-on-the-sphere.md): local coordinate representation of critical points via $\nabla_{\mathbb{S}} H = 0$

## Sources

- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, Lemma 3.1, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).

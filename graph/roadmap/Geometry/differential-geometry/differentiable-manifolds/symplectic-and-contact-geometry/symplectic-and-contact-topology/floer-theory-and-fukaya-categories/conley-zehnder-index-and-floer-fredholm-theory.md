# Conley–Zehnder index and Fredholm index of Floer cylinders

The Conley–Zehnder index assigns an integer grading to every nondegenerate path of symplectic matrices, and the real Fredholm index of the linearized Floer operator along a connecting cylinder equals the difference of the Conley–Zehnder indices of its asymptotic orbits.

Let $n \ge 1$, equip $\mathbb R^{2n}$ with $\omega_0 = \sum_{j=1}^n dx_j \wedge dy_j$ and compatible $J_0$, and denote by $\mathcal{SP}^*(2n)$ the set of continuous paths $\Psi : [0, 1] \to \operatorname{Sp}(2n, \mathbb R)$ with $\Psi(0) = I$ and $\det(I - \Psi(1)) \neq 0$.

1. **Conley–Zehnder index:** There exists a unique map $\mu_{\mathrm{CZ}} : \mathcal{SP}^*(2n) \to \mathbb Z$ that is invariant under homotopy inside $\mathcal{SP}^*(2n)$, additive under direct sums, shifts by $2k$ under concatenation with a loop of Maslov index $k$ in $\operatorname{Sp}(2n, \mathbb R)$, and satisfies the normalization

    $$
    \mu_{\mathrm{CZ}}\bigl(t \mapsto \exp(t J_0 A)\bigr) = \frac{1}{2}\operatorname{sign}(A)
    $$

    for any nondegenerate symmetric matrix $A$ with $\|A\| < 2\pi$ (where $\operatorname{sign}(A)$ is the number of positive eigenvalues minus the number of negative eigenvalues; $\mu_{\mathrm{CZ}}(\Psi)$ equals the Robbin–Salamon Maslov index of the graph path of $\Psi$ relative to the diagonal). Under $\iota_{X_H}\omega_0 = dH$, $X_H = -J_0 \nabla H$, so at a nondegenerate critical point $p$ of a $C^2$-small autonomous Morse function $H$ with Hessian $S$, the linearized flow is $\Psi(t) = \exp(-t J_0 S)$ and

    $$
    \mu_{\mathrm{CZ}}(p) = \frac{1}{2}\operatorname{sign}(-S) = \operatorname{ind}_{\mathrm{Morse}}(p) - n.
    $$

2. **Fredholm index of Floer trajectories:** On a closed symplectic $2n$-manifold $(M, \omega)$, let $u : \mathbb R \times S^1 \to M$ be a finite-energy solution of $\partial_s u + J_t(u)(\partial_t u - X_{H_t}(u)) = 0$ asymptotic to nondegenerate capped orbits $\tilde x_- = [x_-, \bar x_-]$ at $s \to -\infty$ and $\tilde x_+ = [x_+, \bar x_- \# u]$ at $s \to +\infty$ (for $t$-independent solutions, $\dot\gamma = J_0 X_H(\gamma) = +\nabla H(\gamma)$ flows upward in Morse index). Using symplectic trivializations of $u^*TM$ induced by the cappings, the linearized Floer operator

    $$
    D_u : W^{1,p}(\mathbb R \times S^1, u^*TM) \to L^p(\mathbb R \times S^1, u^*TM) \qquad (p > 2)
    $$

    is Fredholm, and its real Fredholm index is

    $$
    \operatorname{ind}_{\mathbb R}(D_u) = \mu_{\mathrm{CZ}}(\tilde x_+) - \mu_{\mathrm{CZ}}(\tilde x_-).
    $$

## Depends on

- [Lagrangian Grassmannian and the Maslov index](../linear-and-local-symplectic-geometry/lagrangian-grassmannian-and-maslov-index.md)
- [Linearized Cauchy–Riemann operator and Riemann–Roch index formula](../pseudoholomorphic-curves-and-gromov-witten-theory/linearized-cauchy-riemann-operator-and-riemann-roch.md)
- [Symplectic action functional and Floer's equation](symplectic-action-functional-and-floer-equation.md)

## Proof depends on

- [Lagrangian Grassmannian and the Maslov index](../linear-and-local-symplectic-geometry/lagrangian-grassmannian-and-maslov-index.md)
- [Linearized Cauchy–Riemann operator and Riemann–Roch index formula](../pseudoholomorphic-curves-and-gromov-witten-theory/linearized-cauchy-riemann-operator-and-riemann-roch.md)
- [Symplectic action functional and Floer's equation](symplectic-action-functional-and-floer-equation.md)

## Sources

- D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the Maslov index*, Comm. Pure Appl. Math. 45 (1992), 1303–1360, Theorem 2.2 and Theorem 2.5, [doi:10.1002/cpa.3160451004](https://doi.org/10.1002/cpa.3160451004).
- J. Robbin and D. Salamon, *The Maslov index for paths*, Topology 32 (1993), 827–844, [doi:10.1016/0040-9383(93)90052-W](https://doi.org/10.1016/0040-9383(93)90052-W).
- M. Audin and M. Damian, *Morse Theory and Floer Homology*, Universitext, Springer, 2014, [doi:10.1007/978-1-4471-5496-9](https://doi.org/10.1007/978-1-4471-5496-9), Chapter 7 and §8.4 (Conley–Zehnder index and spectral flow).

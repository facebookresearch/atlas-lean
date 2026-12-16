# Symplectic action functional and Floer's equation

The critical points of the symplectic action functional on capped contractible loops are the one-periodic orbits of a time-dependent Hamiltonian, and its negative $L^2$-gradient trajectories satisfy Floer's perturbed Cauchy–Riemann equation.

Let $(M, \omega)$ be a closed $2n$-dimensional symplectic manifold ($n \ge 1$), let $H : S^1 \times M \to \mathbb R$ ($S^1 = \mathbb R/\mathbb Z$) be a smooth $1$-periodic Hamiltonian with vector field $X_{H_t}$ defined by $\iota_{X_{H_t}}\omega = dH_t$ and flow $\phi_H^t$, and let $J = \{J_t\}_{t \in S^1}$ be a smooth loop of $\omega$-compatible almost complex structures.

1. A **capped contractible loop** is an equivalence class $[x, \bar x]$ of a smooth loop $x : S^1 \to M$ together with a smooth capping disk $\bar x : D^2 \to M$ satisfying $\bar x|_{\partial D^2} = x$, where $(x, \bar x) \sim (x, \bar x')$ when $\omega(\bar x \# (-\bar x')) = 0$ and $c_1(\bar x \# (-\bar x')) = 0$. The **symplectic action functional** is

    $$
    \mathcal A_H([x, \bar x]) = -\int_{D^2} \bar x^*\omega - \int_0^1 H_t(x(t))\,dt.
    $$

2. For any tangent vector $\xi$ along $x$, the first variation is

    $$
    d\mathcal A_H(\xi) = \int_0^1 \omega\bigl(\dot x(t) - X_{H_t}(x(t)),\, \xi(t)\bigr)\,dt,
    $$

    so the critical points of $\mathcal A_H$ are precisely the capped $1$-periodic orbits of $X_{H_t}$ ($\dot x(t) = X_{H_t}(x(t))$). Such an orbit $x$ is **nondegenerate** if $\det\bigl(I - d\phi_H^1(x(0))\bigr) \neq 0$.

3. With respect to the $L^2$-metric induced by $g_{J_t}(\cdot, \cdot) = \omega(\cdot, J_t\cdot)$, the negative gradient flow equation $\partial_s u = -\nabla \mathcal A_H(u)$ for a smooth cylinder $u : \mathbb R \times S^1 \to M$ (coordinates $(s, t)$) is **Floer's equation**:

    $$
    \partial_s u + J_t(u)\bigl(\partial_t u - X_{H_t}(u)\bigr) = 0.
    $$

    Every finite-energy solution $u$ connecting nondegenerate orbits $x_\pm(t) = \lim_{s\to\pm\infty} u(s, t)$ satisfies the energy–action identity

    $$
    E(u) = \int_{\mathbb R \times S^1} |\partial_s u|_{J_t}^2\,ds\,dt = \mathcal A_H([x_-, \bar x_-]) - \mathcal A_H([x_+, \bar x_- \# u]) < \infty.
    $$

## Depends on

- [Hamiltonian vector fields and the symplectic Poisson bracket](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-vector-field-and-symplectic-poisson-bracket.md)
- [Hamiltonian isotopies and the Hamiltonian diffeomorphism group](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-diffeomorphism-group.md)
- [Global tame and compatible almost complex structures on symplectic manifolds](../pseudoholomorphic-curves-and-gromov-witten-theory/tame-and-compatible-almost-complex-structures-on-manifolds.md)
- [Nonlinear Cauchy–Riemann operator and $J$-holomorphic curves](../pseudoholomorphic-curves-and-gromov-witten-theory/nonlinear-cauchy-riemann-operator-and-j-holomorphic-curves.md)

## Proof depends on

- [Hamiltonian vector fields and the symplectic Poisson bracket](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-vector-field-and-symplectic-poisson-bracket.md)
- [Nonlinear Cauchy–Riemann operator and $J$-holomorphic curves](../pseudoholomorphic-curves-and-gromov-witten-theory/nonlinear-cauchy-riemann-operator-and-j-holomorphic-curves.md)

## Sources

- A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989), 575–611, §1–2, [doi:10.1007/BF01260388](https://doi.org/10.1007/BF01260388).
- M. Audin and M. Damian, *Morse Theory and Floer Homology*, Universitext, Springer, 2014, [doi:10.1007/978-1-4471-5496-9](https://doi.org/10.1007/978-1-4471-5496-9), Chapter 6 and §8.1 (Action functional and Floer's equation).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §12.4 (Hamiltonian Floer homology).

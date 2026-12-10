# Hamiltonian vector fields and the symplectic Poisson bracket

On a symplectic manifold, nondegeneracy associates to each smooth function a Hamiltonian vector field whose flow preserves the symplectic form and the function itself, equipping smooth functions with a Poisson Lie algebra structure.

Let $(M, \omega)$ be a symplectic manifold of dimension $2n$ ($n \ge 1$).

1. For each smooth function $H \in C^\infty(M)$, the **Hamiltonian vector field** $X_H$ is the unique smooth vector field on $M$ satisfying

    $$
    \iota_{X_H} \omega = dH.
    $$

    Because $d(\iota_{X_H}\omega) = d^2 H = 0$, $X_H$ is symplectic, and $dH(X_H) = \omega(X_H, X_H) = 0$, so $H$ is constant along every integral curve of $X_H$. In canonical Darboux coordinates with $\omega = \sum_{i=1}^n dq^i \wedge dp_i$, this yields Hamilton's equations $\dot q^i = \partial H / \partial p_i$ and $\dot p_i = -\partial H / \partial q^i$.

2. The **symplectic Poisson bracket** of $F, G \in C^\infty(M)$ is

    $$
    \{F, G\} = \omega(X_F, X_G) = dF(X_G) = -dG(X_F).
    $$

    It is $\mathbb R$-bilinear, skew-symmetric, obeys the Leibniz rule $\{F, GH\} = G\{F, H\} + H\{F, G\}$, satisfies the Jacobi identity (equivalent to $d\omega = 0$), and obeys the Lie bracket relation $[X_F, X_G] = -X_{\{F, G\}}$. In coordinates with $\omega = \sum_{i=1}^n dq^i \wedge dp_i$,

    $$
    \{F, G\} = \sum_{i=1}^n \left(\frac{\partial F}{\partial q^i}\frac{\partial G}{\partial p_i} - \frac{\partial F}{\partial p_i}\frac{\partial G}{\partial q^i}\right);
    $$

    reversing to $\omega = \sum_{i=1}^n dp_i \wedge dq^i$ (as in the standard Euclidean Poisson bracket page) reverses the sign of the coordinate formula.

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Symplectic vector fields and Cartan's magic formula](../linear-and-local-symplectic-geometry/symplectic-vector-field-and-cartan-formula.md)
- [Standard Poisson bracket on $\mathbb{R}^{2n}$](../../liouville-arnold-theorem/poisson-bracket.md)

## Proof depends on

- [Symplectic vector fields and Cartan's magic formula](../linear-and-local-symplectic-geometry/symplectic-vector-field-and-cartan-formula.md)
- [Standard Poisson bracket on $\mathbb{R}^{2n}$](../../liouville-arnold-theorem/poisson-bracket.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.1 (Hamiltonian vector fields and Poisson brackets).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), §18.1–18.4 (Hamiltonian systems and the Poisson bracket).
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in Mathematics 60, Springer, 1989, [doi:10.1007/978-1-4757-2063-1](https://doi.org/10.1007/978-1-4757-2063-1), Chapter 8, §40 (Poisson brackets on symplectic manifolds).

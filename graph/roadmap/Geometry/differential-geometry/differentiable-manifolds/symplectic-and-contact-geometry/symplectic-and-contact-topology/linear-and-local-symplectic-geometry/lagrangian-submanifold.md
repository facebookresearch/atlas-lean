# Lagrangian submanifolds and graphs of symplectomorphisms

A Lagrangian submanifold of a $2n$-dimensional symplectic manifold is an $n$-dimensional submanifold on which the symplectic form vanishes identically, and a diffeomorphism is symplectic precisely when its graph is Lagrangian.

Let $(M, \omega)$ be a $2n$-dimensional symplectic manifold ($n \ge 1$) and let $i : L \hookrightarrow M$ be a smooth embedded (or immersed) submanifold.

- $L$ is **isotropic** if $i^*\omega = 0$, **coisotropic** if $(T_p L)^{\omega_p} \subseteq T_p L$ for every $p \in L$, **symplectic** if $i^*\omega$ is nondegenerate at every point, and **Lagrangian** if $i^*\omega = 0$ and $\dim L = n$ (equivalently $(T_p L)^{\omega_p} = T_p L$ for all $p \in L$).
- On the product manifold $M_1 \times M_2$ with projections $\pi_1, \pi_2$, the **twisted product symplectic form** is $\widetilde\omega = (-\pi_1^*\omega_1) + \pi_2^*\omega_2$.
- A diffeomorphism $\varphi : (M_1, \omega_1) \to (M_2, \omega_2)$ between symplectic manifolds of dimension $2n$ is a symplectomorphism if and only if its graph $\operatorname{graph}(\varphi) = \{(x, \varphi(x)) : x \in M_1\}$ is a Lagrangian submanifold of $(M_1 \times M_2, \widetilde\omega)$.

## Depends on

- [Symplectic manifold and symplectomorphism](symplectic-manifold-and-symplectomorphism.md)
- [Is Lagrangian](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/is-lagrangian.md)
- [Is Lagrangian iff is Totally Isotropic and two mul finrank eq](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/is-lagrangian-iff-is-totally-isotropic-a-2.md)

## Proof depends on

- [Symplectic manifold and symplectomorphism](symplectic-manifold-and-symplectomorphism.md)
- [Is Lagrangian](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/is-lagrangian.md)
- [Is Lagrangian iff is Totally Isotropic and two mul finrank eq](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/is-lagrangian-iff-is-totally-isotropic-a-2.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.1 and §3.4 (Lagrangian submanifolds and graphs of symplectomorphisms).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), §3.2 (Lagrangian submanifolds and the twisted product criterion).

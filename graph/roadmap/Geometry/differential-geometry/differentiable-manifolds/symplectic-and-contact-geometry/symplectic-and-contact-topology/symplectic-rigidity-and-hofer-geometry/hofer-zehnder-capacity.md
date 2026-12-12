# Hofer–Zehnder capacity

The Hofer–Zehnder capacity of a symplectic manifold is the supremum of maxima of compactly supported nonnegative slow Hamiltonians whose flows possess no nonconstant periodic orbits of period at most one.

Let $(M, \omega)$ be a $2n$-dimensional symplectic manifold ($n \ge 1$, possibly with boundary). A smooth function $H : M \to \mathbb R$ belongs to the class $\mathcal H_{\mathrm{ad}}(M, \omega)$ of **admissible Hamiltonians** if:

1. $H \ge 0$ on $M$, and $H$ vanishes on some nonempty open subset of $M$;

2. there exists a compact set $K \subset M \setminus \partial M$ such that $H(x) = \max_M H$ is constant on $M \setminus K$ (or, in the compactly supported convention, $H$ is supported in a compact subset of $M \setminus \partial M$ and attains its maximum $\max_M H$ on a nonempty open subset);

3. the Hamiltonian vector field $X_H$ has no nonconstant periodic orbits of period $T \in (0, 1]$ (all periodic orbits with period $\le 1$ are constant).

The **Hofer–Zehnder capacity** of $(M, \omega)$ is

$$
c_{\mathrm{HZ}}(M, \omega) = \sup\bigl\{\max_M H : H \in \mathcal H_{\mathrm{ad}}(M, \omega)\bigr\} \in [0, \infty].
$$

It satisfies monotonicity under codimension-$0$ symplectic embeddings and conformality:

$$
c_{\mathrm{HZ}}(M, \alpha\omega) = |\alpha|\,c_{\mathrm{HZ}}(M, \omega) \qquad (\alpha \in \mathbb R \setminus \{0\}),
$$

directly from $X_{\alpha H}^{\alpha\omega} = X_H^\omega$ for $\alpha > 0$ (and reversing orbit orientation without changing periods for $\alpha < 0$, so $|\alpha| H$ is admissible for $\alpha\omega$).

## Depends on

- [Hamiltonian vector fields and the symplectic Poisson bracket](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-vector-field-and-symplectic-poisson-bracket.md)
- [Hamiltonian isotopies and the Hamiltonian diffeomorphism group](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-diffeomorphism-group.md)
- [Symplectic capacity axioms](symplectic-capacity-axioms.md)

## Proof depends on

- [Hamiltonian vector fields and the symplectic Poisson bracket](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-vector-field-and-symplectic-poisson-bracket.md)
- [Symplectic capacity axioms](symplectic-capacity-axioms.md)

## Sources

- H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994, [doi:10.1007/978-3-0348-8540-9](https://doi.org/10.1007/978-3-0348-8540-9), Chapter 3, §3.1 (Definition of the Hofer–Zehnder capacity).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §12.1 (Hofer–Zehnder capacity).

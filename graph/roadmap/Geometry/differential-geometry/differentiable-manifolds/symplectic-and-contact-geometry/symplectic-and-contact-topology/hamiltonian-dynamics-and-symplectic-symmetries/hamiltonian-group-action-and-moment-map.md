# Hamiltonian Lie group actions and equivariant moment maps

A symplectic Lie group action is Hamiltonian when its infinitesimal generators are Hamiltonian vector fields organized into a coadjoint-equivariant moment map, which yields conserved quantities for invariant Hamiltonians.

Let $G$ be a Lie group with Lie algebra $\mathfrak g$ and dual $\mathfrak g^*$, acting smoothly from the left on a symplectic manifold $(M, \omega)$ by symplectomorphisms $\psi_g : M \to M$ ($g \in G$). For each $\xi \in \mathfrak g$, let $X_\xi(p) = \left.\frac{d}{dt}\right|_{t=0} \psi_{\exp(t\xi)}(p)$ be the fundamental vector field (so $[X_\xi, X_\eta] = -X_{[\xi, \eta]}$).

1. A smooth map $\mu : M \to \mathfrak g^*$ is a **moment map** for the action if for every $\xi \in \mathfrak g$ the component function $\mu^\xi(p) = \langle \mu(p), \xi \rangle$ satisfies Hamilton's equation

    $$
    \iota_{X_\xi} \omega = d\mu^\xi,
    $$

    and $\mu$ is **$G$-equivariant** with respect to the coadjoint action on $\mathfrak g^*$: $\mu(\psi_g(p)) = \operatorname{Ad}^*_g(\mu(p))$ for all $g \in G$ and $p \in M$. The quadruple $(M, \omega, G, \mu)$ is a **Hamiltonian $G$-manifold**.

2. Equivalently, when $G$ is connected, the comoment map $\mu^* : \mathfrak g \to C^\infty(M)$, $\xi \mapsto \mu^\xi$, is a Lie algebra homomorphism (satisfying $\{\mu^\xi, \mu^\eta\} = \mu^{[\xi, \eta]}$, consistent with $[X_F, X_G] = -X_{\{F, G\}}$ and $[X_\xi, X_\eta] = -X_{[\xi, \eta]}$) lifting $\xi \mapsto X_\xi$.

3. **Symplectic Noether conservation:** If $H \in C^\infty(M)$ is $G$-invariant, then $\{\mu^\xi, H\} = 0$ for all $\xi \in \mathfrak g$, so $\mu$ is constant along every integral curve of $X_H$.

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Hamiltonian vector fields and the symplectic Poisson bracket](hamiltonian-vector-field-and-symplectic-poisson-bracket.md)
- [Lie Group](../../../lie-theory/lie-groups/lie-group/lie-group.md)

## Proof depends on

- [Hamiltonian vector fields and the symplectic Poisson bracket](hamiltonian-vector-field-and-symplectic-poisson-bracket.md)
- [Lie Group](../../../lie-theory/lie-groups/lie-group/lie-group.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §5.2 (Hamiltonian group actions and moment maps).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), §22.1–22.3 (Hamiltonian actions) and §24.1 (Noether's theorem).

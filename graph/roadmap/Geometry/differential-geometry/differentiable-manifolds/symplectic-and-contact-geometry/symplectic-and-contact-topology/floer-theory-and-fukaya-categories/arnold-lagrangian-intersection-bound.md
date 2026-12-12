# Floer's theorem on Lagrangian intersections and non-displaceability

A closed exact Lagrangian submanifold in a convex symplectic manifold (or any closed Lagrangian with vanishing $\pi_2(M, L)$) cannot be displaced from itself by a Hamiltonian isotopy, and every transverse Hamiltonian image meets it in at least the sum of its $\mathbb F_2$-Betti numbers.

Let $(M, \omega)$ be a symplectic manifold of dimension $2n$ ($n \ge 1$) that is closed or convex at infinity, and let $L \subset (M, \omega)$ be a closed embedded Lagrangian submanifold satisfying $\pi_2(M, L) = 0$ (or $(M, \omega = d\lambda)$ exact with $L$ exact).

Let $\phi \in \operatorname{Ham}(M, \omega)$ be any Hamiltonian diffeomorphism.

1. **Transverse intersection bound:** If $\phi(L)$ intersects $L$ transversely, then

    $$
    \#\bigl(L \cap \phi(L)\bigr) \ge \sum_{k=0}^n \dim_{\mathbb F_2} H_k(L; \mathbb F_2).
    $$

2. **Non-displaceability:** For every $\phi \in \operatorname{Ham}(M, \omega)$ (without transversality assumptions), $L \cap \phi(L) \neq \emptyset$.

**Proof:** In the transverse case, Hamiltonian isotopy invariance and the self-Floer isomorphism give

$$
HF^*(L, \phi(L); \mathbb F_2) \cong HF^*(L, L; \mathbb F_2) \cong H^*(L; \mathbb F_2),
$$

so the number of generators $\#(L \cap \phi(L))$ (the $\mathbb F_2$-dimension of $CF^*(L, \phi(L); \mathbb F_2)$) is at least $\sum_{k=0}^n \dim_{\mathbb F_2} H^k(L; \mathbb F_2)$. If $L \cap \phi(L) = \emptyset$, compactness of $L$ and $\phi(L)$ would keep them disjoint after a $C^1$-small Hamiltonian perturbation making them transverse, contradicting part 1 since $\dim H^0(L; \mathbb F_2) \ge 1$.

## Depends on

- [Lagrangian submanifolds and graphs of symplectomorphisms](../linear-and-local-symplectic-geometry/lagrangian-submanifold.md)
- [Hamiltonian isotopies and the Hamiltonian diffeomorphism group](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-diffeomorphism-group.md)
- [Lagrangian intersection Floer homology](lagrangian-intersection-floer-homology.md)

## Proof depends on

- [Lagrangian intersection Floer homology](lagrangian-intersection-floer-homology.md)

## Sources

- A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. 28 (1988), 513–547, Theorem 1, [doi:10.4310/jdg/1214442477](https://doi.org/10.4310/jdg/1214442477).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §12.4 (Arnold's Lagrangian intersection conjecture for exact Lagrangians).

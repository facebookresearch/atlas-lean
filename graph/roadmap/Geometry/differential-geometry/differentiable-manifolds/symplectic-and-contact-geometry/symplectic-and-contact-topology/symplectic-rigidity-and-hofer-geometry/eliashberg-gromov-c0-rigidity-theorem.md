# Eliashberg–Gromov $C^0$ symplectic rigidity theorem

The group of symplectomorphisms of a symplectic manifold is closed inside the diffeomorphism group in the compact-open ($C^0$) topology: any smooth diffeomorphism that is a uniform limit of symplectomorphisms is itself symplectic.

Let $(M, \omega)$ be a symplectic manifold of dimension $2n$ ($n \ge 1$). Suppose $\{\varphi_k\}_{k \ge 1}$ is a sequence in $\operatorname{Symp}(M, \omega)$ that converges uniformly on compact subsets of $M$ (in the compact-open $C^0$ topology) to a $C^1$ diffeomorphism $\varphi : M \to M$.

Then $\varphi \in \operatorname{Symp}(M, \omega)$, i.e., $\varphi^*\omega = \omega$ everywhere on $M$.

Equivalently, $\operatorname{Symp}(M, \omega)$ is closed in $\operatorname{Diff}(M)$ with respect to the $C^0$ topology. The local proof reduces via Darboux charts and rescaling to showing that if a linear isomorphism $A \in \operatorname{GL}(2n, \mathbb R)$ preserves the Gromov width of every bounded open set (or every ellipsoid) in $(\mathbb R^{2n}, \omega_0)$ and preserves orientation, then $A^*\omega_0 = \pm \omega_0$; for $n = 1$ orientation fixes the sign, and for $n \ge 2$ the sign is fixed by preserving $\omega_0$ on symplectic $2$-planes (or by passing to $(M \times \mathbb R^2, \omega \oplus \omega_0)$).

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Darboux–Weinstein symplectic neighborhood theorem](../linear-and-local-symplectic-geometry/darboux-weinstein-symplectic-neighborhood-theorem.md)
- [Symplectic capacity axioms](symplectic-capacity-axioms.md)
- [Gromov's non-squeezing theorem](gromov-non-squeezing-theorem.md)

## Proof depends on

- [Darboux–Weinstein symplectic neighborhood theorem](../linear-and-local-symplectic-geometry/darboux-weinstein-symplectic-neighborhood-theorem.md)
- [Gromov's non-squeezing theorem](gromov-non-squeezing-theorem.md)

## Sources

- Y. Eliashberg, *A theorem on the structure of wave fronts and its applications in symplectic topology*, Funct. Anal. Appl. 21 (1987), 227–232, [doi:10.1007/BF02577138](https://doi.org/10.1007/BF02577138).
- H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994, [doi:10.1007/978-3-0348-8540-9](https://doi.org/10.1007/978-3-0348-8540-9), Chapter 2, §2.2, Theorem 1 (Eliashberg–Gromov $C^0$ rigidity from capacities).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §12.2 (Eliashberg–Gromov $C^0$ rigidity theorem).

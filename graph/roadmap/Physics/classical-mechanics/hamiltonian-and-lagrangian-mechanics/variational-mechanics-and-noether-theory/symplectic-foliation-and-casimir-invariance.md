# Weinstein splitting and symplectic foliation of Poisson manifolds

Every finite-dimensional smooth Poisson manifold decomposes into immersed symplectic leaves tangent to its Hamiltonian vector fields, and every Casimir function is constant along every Hamiltonian flow.

Let $(P, \Pi)$ be a finite-dimensional smooth Poisson manifold with bundle map $\Pi^\sharp : T^*P \to TP$. The rank of $\Pi$ at $x \in P$ is $\operatorname{rank}(\Pi^\sharp_x)$, which is always an even integer $2k(x)$ because $\Pi_x$ is skew-symmetric. The characteristic distribution at $x \in P$ is

$$
\mathcal{D}_x = \operatorname{im}(\Pi^\sharp_x) = \{ X_f(x) : f \in C^\infty(P) \} \subseteq T_x P.
$$

**Theorem (Weinstein splitting and symplectic foliation).**

1. **Local splitting (Weinstein 1983):** For every point $x_0 \in P$ where $\operatorname{rank}(\Pi^\sharp_{x_0}) = 2k$, there exist an open neighborhood $U$ of $x_0$ and a Poisson diffeomorphism from $(U, \Pi|_U)$ onto a product $(V_1 \times V_2, \Pi_{\mathrm{can}} \oplus \Pi_{\mathrm{trans}})$, where $(V_1, \Pi_{\mathrm{can}})$ is an open neighborhood of $0 \in \mathbb{R}^{2k}$ with the standard Darboux symplectic Poisson structure and $(V_2, \Pi_{\mathrm{trans}})$ is a Poisson manifold of dimension $\dim P - 2k$ whose Poisson bivector vanishes at the image of $x_0$.
2. **Symplectic foliation:** The generalized distribution $\mathcal{D}$ is integrable in the sense of Stefan–Sussmann. Its maximal integral manifolds partition $P$ into immersed connected submanifolds $S \hookrightarrow P$, each carrying a unique smooth symplectic form $\omega_S$ determined by $\omega_S(X_f, X_g) = \{f, g\}|_S$.
3. **Invariance:** Every integral curve of any Hamiltonian vector field $X_h$ stays within a single symplectic leaf $S$, and every Casimir function $C \in C^\infty(P)$ is locally constant on every symplectic leaf and conserved along every Hamiltonian flow ($\frac{d}{dt}(C \circ \gamma) = \{C, h\}(\gamma) = 0$).

## Depends on

- [Poisson manifolds and Hamiltonian vector fields](poisson-manifold-and-hamiltonian-vector-fields.md)
- [Darboux's theorem](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/darboux-s-theorem/darboux.md)

## Proof depends on

- [Poisson manifolds and Hamiltonian vector fields](poisson-manifold-and-hamiltonian-vector-fields.md)
- [Darboux's theorem](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/darboux-s-theorem/darboux.md)

## Sources

- A. Weinstein, "The local structure of Poisson manifolds", *Journal of Differential Geometry* 18 (1983), 523–557. https://doi.org/10.4310/jdg/1214437787, §2, Theorem 2.1 (local splitting theorem for Poisson manifolds and symplectic foliation).
- J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied Mathematics 17, Springer, 1999. https://doi.org/10.1007/978-0-387-21792-5, Chapter 10, §10.4, Theorem 10.4.4 (symplectic stratification of Poisson manifolds).

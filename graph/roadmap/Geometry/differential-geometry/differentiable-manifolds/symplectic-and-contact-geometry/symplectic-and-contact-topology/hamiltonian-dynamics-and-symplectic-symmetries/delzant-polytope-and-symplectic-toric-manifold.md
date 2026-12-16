# Symplectic toric manifolds and Delzant polytopes

A symplectic toric manifold is a compact connected $2n$-dimensional symplectic manifold with an effective Hamiltonian action of an $n$-torus, and its moment image is a Delzant polytope satisfying simplicity, rationality, and unimodular smoothness at every vertex.

Let $n \ge 1$, and identify the Lie algebra $\mathfrak t$ of $T^n = \mathbb R^n / (2\pi \mathbb Z)^n$ with $\mathbb R^n$ (with lattice $\mathbb Z^n$) and its dual $\mathfrak t^*$ with $(\mathbb R^n)^*$ (with dual lattice $(\mathbb Z^n)^*$).

1. A **symplectic toric manifold** is a compact connected $2n$-dimensional Hamiltonian $T^n$-manifold $(M, \omega, T^n, \mu)$ whose $T^n$-action is **effective** (the kernel of $T^n \to \operatorname{Symp}(M, \omega)$ is trivial). Because the $n$ components of $\mu$ Poisson-commute and are generically independent, every symplectic toric manifold is a completely integrable Hamiltonian system.
2. A **Delzant polytope** $\Delta \subset (\mathbb R^n)^*$ is a compact convex polytope of dimension $n$ that is:
   - **simple:** exactly $n$ edges meet at each vertex $p \in \Delta$;
   - **rational:** every edge emanating from a vertex $p$ has the form $p + t u_i$ ($t \ge 0$) for some integer vector $u_i \in (\mathbb Z^n)^*$;
   - **smooth (unimodular):** at each vertex $p$, the primitive integer edge vectors $u_1, \dots, u_n \in (\mathbb Z^n)^*$ form a $\mathbb Z$-basis of $(\mathbb Z^n)^*$.

## Depends on

- [Hamiltonian Lie group actions and equivariant moment maps](hamiltonian-group-action-and-moment-map.md)
- [Atiyah–Guillemin–Sternberg convexity theorem](atiyah-guillemin-sternberg-convexity-theorem.md)
- [Liouville–Arnold theorem](../../liouville-arnold-theorem/liouville-arnold.md)

## Proof depends on

- [Atiyah–Guillemin–Sternberg convexity theorem](atiyah-guillemin-sternberg-convexity-theorem.md)
- [Liouville–Arnold theorem](../../liouville-arnold-theorem/liouville-arnold.md)

## Sources

- T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc. Math. France 116 (1988), 315–339, [doi:10.24033/bsmf.2100](https://doi.org/10.24033/bsmf.2100).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), §28.1–28.2 (Symplectic toric manifolds and Delzant polytopes).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §5.5 (Toric manifolds and Delzant polytopes).

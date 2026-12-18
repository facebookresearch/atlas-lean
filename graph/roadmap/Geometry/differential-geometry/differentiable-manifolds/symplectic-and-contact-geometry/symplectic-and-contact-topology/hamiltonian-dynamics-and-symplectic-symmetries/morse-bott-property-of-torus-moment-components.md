# Morse–Bott property of Hamiltonian torus moment components

Every linear component of the moment map of a Hamiltonian torus action on a compact symplectic manifold is a Morse–Bott function whose critical submanifolds are symplectic with even Morse–Bott indices, forcing all level sets to be connected.

Let $(M, \omega, T^k, \mu)$ be a compact connected $2n$-dimensional Hamiltonian $T^k$-manifold with moment map $\mu : M \to \mathfrak t^*$. For any $\xi \in \mathfrak t$, consider the component function $\mu^\xi = \langle \mu, \xi \rangle : M \to \mathbb R$.

1. Every connected component $C$ of the critical set $\operatorname{Crit}(\mu^\xi) = \{p \in M : X_\xi(p) = 0\}$ is a closed symplectic submanifold of $(M, \omega)$.
2. At each $p \in C$, a $T^k$-invariant $\omega$-compatible complex structure $J$ splits $T_p M = T_p C \oplus (T_p C)^\omega$ into complex $1$-dimensional weight spaces with nonzero real weights $\lambda_j = \alpha_j(\xi)$ on the normal bundle, so the normal Hessian of $\mu^\xi$ is nondegenerate and its negative-definite and positive-definite eigenspaces are $J$-invariant, hence **even-dimensional**.
3. Thus $\mu^\xi$ is a **Morse–Bott function** with all Morse–Bott indices and co-indices even. Consequently, $\mu^\xi$ has a unique local maximum value, a unique local minimum value, and every level set $(\mu^\xi)^{-1}(c)$ ($c \in \mathbb R$) is connected (possibly empty).

## Depends on

- [Contractibility of compatible almost complex structures](../linear-and-local-symplectic-geometry/contractibility-of-compatible-almost-complex-structures.md)
- [Hamiltonian Lie group actions and equivariant moment maps](hamiltonian-group-action-and-moment-map.md)
- [Morse lemma](../../../differential-topology/morse-theory/morse-lemma.md)

## Proof depends on

- [Contractibility of compatible almost complex structures](../linear-and-local-symplectic-geometry/contractibility-of-compatible-almost-complex-structures.md)
- [Hamiltonian Lie group actions and equivariant moment maps](hamiltonian-group-action-and-moment-map.md)
- [Morse lemma](../../../differential-topology/morse-theory/morse-lemma.md)

## Sources

- M. F. Atiyah, *Convexity and commuting Hamiltonians*, Bull. London Math. Soc. 14 (1982), 1–15, Lemma 2.2, [doi:10.1112/blms/14.1.1](https://doi.org/10.1112/blms/14.1.1).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §5.5 (Morse–Bott structure of torus moment components).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), §27.1–27.2 (Even-index Morse–Bott lemma).

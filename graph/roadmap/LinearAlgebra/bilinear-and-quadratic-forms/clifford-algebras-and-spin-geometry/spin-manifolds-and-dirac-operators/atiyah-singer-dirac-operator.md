# Atiyah–Singer spin Dirac operator and twisted Dirac operators

The Atiyah–Singer Dirac operator is the canonical first-order differential operator obtained by composing the spin covariant derivative with Clifford multiplication, extending directly to any Dirac bundle or spinor bundle twisted by a Hermitian vector bundle with metric-compatible connection.

Let $(M, g)$ be an oriented $n$-dimensional Riemannian manifold ($n \ge 1$).

1. **General Dirac operator:** For any Dirac bundle $(S, c, \langle\cdot,\cdot\rangle_S, \nabla^S)$ over $(M, g)$, the **Dirac operator** $D : \Gamma^\infty(M, S) \to \Gamma^\infty(M, S)$ is defined coordinate-independently as the composition

$$
\Gamma^\infty(M, S) \xrightarrow{\;\nabla^S\;} \Gamma^\infty(M, T^*M \otimes S) \xrightarrow{\;\sharp \otimes \mathrm{id}\;} \Gamma^\infty(M, TM \otimes S) \xrightarrow{\;c\;} \Gamma^\infty(M, S).
$$

In any local orthonormal tangent frame $\{e_1, \dots, e_n\}$,

$$
(D\psi)(x) = \sum_{j=1}^n e_j \cdot \nabla^S_{e_j} \psi(x).
$$

2. **Spin and twisted Atiyah–Singer Dirac operators:** When $(M, g)$ is a spin manifold, taking $S = \Sigma M$ with $\nabla^\Sigma$ defines the **spin Dirac operator** $D$. Given an auxiliary smooth Hermitian vector bundle $(E, \langle\cdot,\cdot\rangle_E, \nabla^E)$ with a **metric-compatible (Hermitian) connection** $\nabla^E$, the tensor bundle $\Sigma M \otimes E$ with product Hermitian metric, product connection $\nabla^{\Sigma \otimes E} = \nabla^\Sigma \otimes 1 + 1 \otimes \nabla^E$, and Clifford action $X \cdot (\psi \otimes s) = (X \cdot \psi) \otimes s$ is a Dirac bundle whose Dirac operator $D_E$ is the **twisted Dirac operator**.
3. **Chiral Dirac operators in even dimensions:** When $n = 2m$ is even, $D_E$ anticommutes with $\omega_{\mathbb{C}} \otimes \mathrm{id}_E$ and therefore interchanges chiralities, splitting into

$$
D_E^+ : \Gamma^\infty(M, \Sigma^+ M \otimes E) \longrightarrow \Gamma^\infty(M, \Sigma^- M \otimes E), \qquad D_E^- : \Gamma^\infty(M, \Sigma^- M \otimes E) \longrightarrow \Gamma^\infty(M, \Sigma^+ M \otimes E).
$$

## Depends on

- [Clifford bundle and Clifford module (Dirac) bundle of a Riemannian manifold](clifford-bundle-and-clifford-module-bundle.md)
- [Levi-Civita spin connection on the spinor bundle](levi-civita-spin-connection.md)

## Proof depends on

- [Clifford bundle and Clifford module (Dirac) bundle of a Riemannian manifold](clifford-bundle-and-clifford-module-bundle.md)
- [Levi-Civita spin connection on the spinor bundle](levi-civita-spin-connection.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. II (pp. 77–165).
- N. Berline, E. Getzler, and M. Vergne, [*Heat Kernels and Dirac Operators*](https://doi.org/10.1007/978-3-642-58088-8), Springer, 1992, Ch. 3, §3.3 (pp. 110–117).
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 3.

# Atiyah–Singer spin Dirac operator and twisted Dirac operators

Let $(M,g)$ be an oriented Riemannian spin manifold of dimension $n\ge1$. Use its spin structure and orientation for the spinor bundle and, in even dimension, the chirality labels.

1. **Spin and twisted Atiyah–Singer Dirac operators:** Let $\Sigma M$ denote the complex spinor bundle and $\nabla^\Sigma$ its Levi-Civita spin connection. Taking $S = \Sigma M$ with $\nabla^\Sigma$ defines the **spin Dirac operator** $D$. Given an auxiliary smooth Hermitian vector bundle $(E, \langle\cdot,\cdot\rangle_E, \nabla^E)$ with a **metric-compatible (Hermitian) connection** $\nabla^E$, the tensor bundle $\Sigma M \otimes E$ with product Hermitian metric, product connection $\nabla^{\Sigma \otimes E} = \nabla^\Sigma \otimes 1 + 1 \otimes \nabla^E$, and Clifford action $X \cdot (\psi \otimes s) = (X \cdot \psi) \otimes s$ is a Dirac bundle whose Dirac operator $D_E$ is the **twisted Dirac operator**.
2. **Chiral Dirac operators in even dimensions:** When $n=2m$ is even, write $\omega_{\mathbb C}$ for the complex volume element and $\Sigma^\pm M$ for its $\pm1$ eigenbundles. Then $D_E$ anticommutes with $\omega_{\mathbb{C}} \otimes \mathrm{id}_E$ and therefore interchanges chiralities, splitting into

$$
D_E^+ : \Gamma^\infty(M, \Sigma^+ M \otimes E) \longrightarrow \Gamma^\infty(M, \Sigma^- M \otimes E), \qquad D_E^- : \Gamma^\infty(M, \Sigma^- M \otimes E) \longrightarrow \Gamma^\infty(M, \Sigma^+ M \otimes E).
$$

## Depends on

- [The operator of a Dirac bundle](operator-of-a-dirac-bundle.md)
- [Complex spinor bundle and chiral half-spinor splitting](spinor-bundle-and-chirality-splitting.md)
- [Clifford bundle and Clifford module (Dirac) bundle of a Riemannian manifold](clifford-bundle-and-clifford-module-bundle.md)
- [Levi-Civita spin connection on the spinor bundle](levi-civita-spin-connection.md)

## Proof depends on

- [Clifford bundle and Clifford module (Dirac) bundle of a Riemannian manifold](clifford-bundle-and-clifford-module-bundle.md)
- [Levi-Civita spin connection on the spinor bundle](levi-civita-spin-connection.md)

## Sources

- K. Wernli, [*Lecture Notes on Spin Geometry*](https://arxiv.org/pdf/1911.09766v1), 25 November 2019, arXiv:1911.09766v1, Definition 2.3.27 and Remark 2.3.28, p. 72, Proposition 2.4.11 and Definition 2.4.12, pp. 76–77 (spin operator, chirality and twist by a bundle placed in even degree).
- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. II (pp. 77–165) (not read; unverified).
- N. Berline, E. Getzler, and M. Vergne, [*Heat Kernels and Dirac Operators*](https://doi.org/10.1007/978-3-642-58088-8), Springer, 1992, Ch. 3, §3.3 (pp. 110–117) (not read; unverified).
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 3 (not read; unverified).

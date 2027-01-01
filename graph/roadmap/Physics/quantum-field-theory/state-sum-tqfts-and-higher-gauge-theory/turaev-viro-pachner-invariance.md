# Pachner-move invariance of the Turaev–Viro–Barrett–Westbury state sum

For any spherical fusion category $\mathcal{C}$ over $\mathbb{C}$ with $\dim(\mathcal{C}) \ne 0$, the Turaev–Viro–Barrett–Westbury state sum is invariant under 3D Pachner $2\text{--}3$ and $1\text{--}4$ moves and defines a 3D oriented Atiyah–Segal TQFT.

Let $\mathcal{C}$ be a [spherical fusion category](../fusion-and-modular-tensor-categories/pivotal-and-spherical-fusion-categories.md) over $\mathbb{C}$ with $\dim(\mathcal{C}) \ne 0$, and let $Z_{\mathrm{TV}}^{\mathcal{C}}(M, \mathcal{T})$ be the [Turaev–Viro–Barrett–Westbury state sum](turaev-viro-barrett-westbury-state-sum.md) on a closed oriented combinatorial $3$-manifold $(M, \mathcal{T})$.

**Theorem (Barrett–Westbury / Turaev–Viro invariance theorem).**

1. **Invariance under the $2\text{--}3$ Pachner move:** The [skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md) (Biedenharn–Elliott identity) for the tetrahedral $6j$-tensors equates the contraction of two $3$-simplices sharing a face with the sum over the interior edge label $e$ (weighted by $d_e$) of the contraction of three $3$-simplices sharing $e$.
2. **Invariance under the $1\text{--}4$ Pachner move:** Using $2\text{--}3$ invariance together with the orthogonality relation of tetrahedral $6j$-tensors and sphericality, summing over the four interior edge labels incident to the inserted vertex produces a scalar factor $\sum_{a \in \mathrm{Irr}(\mathcal{C})} d_a^2 = \dim(\mathcal{C})$, which cancels the vertex normalization factor $\dim(\mathcal{C})^{-1}$.
3. **Topological invariant and 3D TQFT:** By [Pachner's theorem](pachner-moves-and-pl-triangulation-equivalence.md), together with the identifications of the multiplicity spaces that spherical duality gives when the branching changes, $Z_{\mathrm{TV}}^{\mathcal{C}}(M, \mathcal{T})$ is independent of both the triangulation $\mathcal{T}$ and the branching structure, yielding a PL topological invariant $Z_{\mathrm{TV}}^{\mathcal{C}}(M)$ of closed oriented $3$-manifolds that extends to a $3$-dimensional oriented [Atiyah–Segal TQFT](atiyah-segal-tqft-axioms.md).

## Depends on

- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Pivotal and spherical fusion categories](../fusion-and-modular-tensor-categories/pivotal-and-spherical-fusion-categories.md)
- [Turaev–Viro–Barrett–Westbury state sum](turaev-viro-barrett-westbury-state-sum.md)
- [Pachner's theorem on bistellar moves and PL manifold equivalence](pachner-moves-and-pl-triangulation-equivalence.md)
- [Atiyah–Segal axioms for topological quantum field theories](atiyah-segal-tqft-axioms.md)

## Proof depends on

- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Pivotal and spherical fusion categories](../fusion-and-modular-tensor-categories/pivotal-and-spherical-fusion-categories.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)
- [Turaev–Viro–Barrett–Westbury state sum](turaev-viro-barrett-westbury-state-sum.md)
- [Pachner's theorem on bistellar moves and PL manifold equivalence](pachner-moves-and-pl-triangulation-equivalence.md)
- [Atiyah–Segal axioms for topological quantum field theories](atiyah-segal-tqft-axioms.md)

## Sources

- [J. W. Barrett, B. W. Westbury, *Invariants of piecewise-linear 3-manifolds*, Trans. Amer. Math. Soc. 348 (1996), 3997–4022, Theorem 5.1 and Proposition 5.2](https://doi.org/10.1090/s0002-9947-96-01660-1)
- [V. G. Turaev, O. Ya. Viro, *State sum invariants of 3-manifolds and quantum 6j-symbols*, Topology 31 (1992), 865–902, Theorem 1.1](https://doi.org/10.1016/0040-9383(92)90015-a)
- [V. Turaev, A. Virelizier, *Monoidal Categories and Topological Field Theory*, Progress in Mathematics 322, Birkhäuser (2017), Theorem 13.1](https://doi.org/10.1007/978-3-319-49834-8)

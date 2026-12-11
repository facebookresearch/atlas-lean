# Crane–Yetter–Kauffman 4D state-sum TQFT

For a ribbon fusion category $\mathcal{B}$ over $\mathbb{C}$ with $\dim(\mathcal{B}) \ne 0$, the Crane–Yetter–Kauffman state sum assigns a 4D Pachner-invariant scalar to a closed oriented triangulated $4$-manifold by contracting $15j$-symbols over face and tetrahedron labellings.

Let $\mathcal{B}$ be a [ribbon fusion category](../fusion-and-modular-tensor-categories/ribbon-categories-and-topological-twists.md) over $\mathbb{C}$ with simple objects $\mathrm{Irr}(\mathcal{B})$, [quantum dimensions](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md) $d_a \ne 0$, global dimension $\dim(\mathcal{B}) = \sum_a d_a^2 \ne 0$, and skeletal [$F$-symbols](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md) and [$R$-symbols](../fusion-and-modular-tensor-categories/braiding-r-symbols-and-hexagon-equations.md). Let $(M, \mathcal{T})$ be a closed oriented combinatorial $4$-manifold with branching structure.

A **coloring** $(\ell_2, \ell_3)$ assigns a simple object $\ell_2(f) \in \mathrm{Irr}(\mathcal{B})$ to every $2$-simplex $f \in F(\mathcal{T})$ and a simple object $\ell_3(\tau) \in \mathrm{Irr}(\mathcal{B})$ to every $3$-simplex $\tau \in T_3(\mathcal{T})$ (indexing a channel in the fusion of the four face labels bounding $\tau$). Each $4$-simplex $\sigma \in T_4(\mathcal{T})$ has five boundary $3$-simplices and ten $2$-simplices; evaluating the associated braided ribbon-graph diagram (built from $F$- and $R$-symbols and twists) produces a **$15j$-tensor** $|15j(\sigma; \ell_2, \ell_3)|^{\varepsilon(\sigma)}$ with relative orientation $\varepsilon(\sigma) \in \{+1, -1\}$.

The **Crane–Yetter–Kauffman 4D state sum** is

$$
Z_{\mathrm{CY}}^{\mathcal{B}}(M, \mathcal{T}) = \dim(\mathcal{B})^{|V(\mathcal{T})| - |E(\mathcal{T})|} \sum_{\ell_2, \ell_3} \frac{\prod_{f \in F(\mathcal{T})} d_{\ell_2(f)}}{\prod_{\tau \in T_3(\mathcal{T})} d_{\ell_3(\tau)}} \operatorname{contr}_{\mathcal{T}}\!\left(\bigotimes_{\sigma \in T_4(\mathcal{T})} |15j(\sigma; \ell_2, \ell_3)|^{\varepsilon(\sigma)}\right),
$$

where $\dim(\mathcal{B}) \ne 0$ and every $d_a \ne 0$ guarantee non-vanishing denominators. By invariance under the 4D [Pachner moves](pachner-moves-and-pl-triangulation-equivalence.md) (proved by Crane–Kauffman–Yetter, Theorem 3.2, via the Blob Lemma 3.5), $Z_{\mathrm{CY}}^{\mathcal{B}}(M, \mathcal{T})$ is independent of the choice of triangulation $\mathcal{T}$ and defines a PL invariant of closed oriented $4$-manifolds. Here $\operatorname{contr}_{\mathcal{T}}$ contracts, for every $3$-simplex $\tau$, the two trivalent multiplicity spaces of its channel $\ell_3(\tau)$ with their duals in the other $4$-simplex containing $\tau$; with multiplicity-free fusion rules these spaces are one-dimensional.

## Depends on

- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Braiding R-symbols and the skeletal hexagon equations](../fusion-and-modular-tensor-categories/braiding-r-symbols-and-hexagon-equations.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)
- [Ribbon fusion categories and topological twists](../fusion-and-modular-tensor-categories/ribbon-categories-and-topological-twists.md)
- [Pachner's theorem on bistellar moves and PL manifold equivalence](pachner-moves-and-pl-triangulation-equivalence.md)

## Proof depends on

- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Braiding R-symbols and the skeletal hexagon equations](../fusion-and-modular-tensor-categories/braiding-r-symbols-and-hexagon-equations.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)
- [Ribbon fusion categories and topological twists](../fusion-and-modular-tensor-categories/ribbon-categories-and-topological-twists.md)
- [Pachner's theorem on bistellar moves and PL manifold equivalence](pachner-moves-and-pl-triangulation-equivalence.md)

## Sources

- [L. Crane, L. H. Kauffman, D. N. Yetter, *State-sum invariants of 4-manifolds*, J. Knot Theory Ramifications 6 (1997), 177–234, Sections 2 and 3, Theorem 3.2](https://doi.org/10.1142/s0218216597000145)

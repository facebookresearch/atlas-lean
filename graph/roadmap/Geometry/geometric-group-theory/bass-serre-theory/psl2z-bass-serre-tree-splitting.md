# Bass–Serre tree splitting of PSL_2(Z) and SL_2(Z)

The modular group $\mathrm{PSL}_2(\mathbb{Z})$ acts without inversions on the $(2, 3)$-biregular tree embedded in $\mathbb{H}^2$ along the unit-circle arc from $i$ to $\rho = e^{2\pi i / 3}$, with that arc as strict fundamental domain and vertex stabilizers of orders $2$ and $3$, realizing the free-product and amalgam splittings of $\mathrm{PSL}_2(\mathbb{Z})$ and $\mathrm{SL}_2(\mathbb{Z})$.

Let $S, U \in \mathrm{PSL}_2(\mathbb{Z})$ be the images of Serre's matrices

$$
\widetilde{S} = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix},
\qquad
\widetilde{U} = \begin{pmatrix} 0 & -1 \\ 1 & 1 \end{pmatrix}
$$

in $\mathrm{SL}_2(\mathbb{Z})$, acting on the upper half-plane $\mathbb{H}^2$ by $S(z) = -1/z$ and $U(z) = -1/(z + 1)$. Direct matrix computation verifies $\widetilde{S}^2 = -I$ (order $4$ in $\mathrm{SL}_2(\mathbb{Z})$, order $2$ in $\mathrm{PSL}_2(\mathbb{Z})$) and $\widetilde{U}^3 = -I$ (trace $+1$, order $6$ in $\mathrm{SL}_2(\mathbb{Z})$, order $3$ in $\mathrm{PSL}_2(\mathbb{Z})$), with fixed points $S(i) = i$ and $U(\rho) = -1/(\rho + 1) = \rho$ at $\rho = e^{2\pi i / 3} = -\tfrac{1}{2} + \tfrac{\sqrt{3}}{2} i$. Let $e_0$ be the hyperbolic geodesic arc along the unit circle $|z| = 1$ connecting $P = i$ to $Q = \rho$.

**Theorem (Serre, Ch. I, §4.2).**

1. The union $T$ of all translates $g(e_0)$ ($g \in \mathrm{PSL}_2(\mathbb{Z})$) inside $\mathbb{H}^2$ is a $(2, 3)$-biregular Serre tree (vertices in the orbit of $P$ have degree $2$; vertices in the orbit of $Q$ have degree $3$).
2. $\mathrm{PSL}_2(\mathbb{Z})$ acts on $T$ without inversions with the single edge $e_0$ as strict fundamental domain, vertex stabilizers $\langle S \rangle \cong \mathbb{Z}/2\mathbb{Z}$ at $P$ and $\langle U \rangle \cong \mathbb{Z}/3\mathbb{Z}$ at $Q$, and trivial edge stabilizer $\operatorname{Stab}(e_0) = \{1\}$.
3. By the Bass–Serre segment characterization,

    $$
    \mathrm{PSL}_2(\mathbb{Z}) \cong (\mathbb{Z}/2\mathbb{Z}) * (\mathbb{Z}/3\mathbb{Z}),
    \qquad
    \mathrm{SL}_2(\mathbb{Z}) \cong (\mathbb{Z}/4\mathbb{Z}) *_{\mathbb{Z}/2\mathbb{Z}} (\mathbb{Z}/6\mathbb{Z}),
    $$

    where the lifted action of $\mathrm{SL}_2(\mathbb{Z})$ on $T$ has global edge stabilizer $\{\pm I\} \cong \mathbb{Z}/2\mathbb{Z}$.

## Background

- [$\mathrm{SL}_2(\mathbb{Z})$ as an amalgamated free product](../ping-pong-and-free-subgroups/sl2z-as-an-amalgamated-free-product.md): algebraic presentation proof; this page constructs the geometric $(2, 3)$-biregular Bass–Serre tree inside $\mathbb{H}^2$.

## Depends on

- [Bass–Serre tree characterization of amalgamated free products](amalgam-tree-characterization.md)
- [Fuchsian groups and Dirichlet fundamental polygons](../lattices-and-rigidity/paradoxicality-and-fuchsian-kleinian/fuchsian-groups-and-dirichlet-polygons.md)
- [Free product of monoids and groups](../../../GroupTheory/free-groups/free-products/free-product.md)

## Proof depends on

- [Bass–Serre tree characterization of amalgamated free products](amalgam-tree-characterization.md)
- [Fuchsian groups and Dirichlet fundamental polygons](../lattices-and-rigidity/paradoxicality-and-fuchsian-kleinian/fuchsian-groups-and-dirichlet-polygons.md)

## Sources

- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7), Chapter I, Section 4.2.

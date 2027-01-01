# Filtered cup products on the cohomological Serre pages

Let $p\colon X\to B$ be a Serre fibration over a path-connected CW complex, with nonempty fibre $F$. Let $R$ be a commutative ring with identity. No restriction on the monodromy is needed.

For nonnegative integers $i,j$, the $(i,j)$-simplices of the bisimplicial model are pairs of continuous maps

$$
\sigma\colon\Delta^i\to B,\qquad
\ell\colon\Delta^i\times\Delta^j\to X,\qquad
p\circ\ell=\sigma\circ\operatorname{pr}_1.
$$

Here $\Delta^k$ is the standard topological $k$-simplex and $\operatorname{pr}_1$ projects onto the first factor. The horizontal and vertical operators act by precomposition in the first and second variables, respectively. Let $C^{i,j}$ be the $R$-valued functions on these pairs. On the total cochains $C^n=\bigoplus_{i+j=n}C^{i,j}$ use the differential $D=d_h+(-1)^i d_v$ on $C^{i,j}$, where $d_h,d_v$ are the alternating face coboundaries. Filter by base degree:

$$
\mathcal F^s C^n=\bigoplus_{i+j=n,\ i\ge s} C^{i,j}.
$$

The Alexander–Whitney diagonals in the two directions give a natural $R$-bilinear cochain pairing. For inputs of bidegrees $(s,t)$ and $(u,v)$ it multiplies their values on the front $(s,t)$ and back $(u,v)$ faces of a single $(s+u,t+v)$-simplex, with the sign $(-1)^{tu}$ for interchanging the first vertical and second horizontal factors.

This pairing sends $\mathcal F^s C^m\times\mathcal F^u C^n$ into $\mathcal F^{s+u} C^{m+n}$. From page $2$ onward the column spectral sequence identifies with the cohomological Serre spectral sequence of $p$, and the pairing induces products

$$
E_r^{s,t}\times E_r^{u,v}\longrightarrow E_r^{s+u,t+v}
\qquad(r\ge 2;\ s,t,u,v\ge 0).
$$

These products are $R$-bilinear and natural under pullback by maps of fibrations. All indices are integers.

## Depends on

- [Cohomological Serre spectral sequence](cohomological-serre-spectral-sequence.md)
- [The cup product in singular cohomology](../homology-cohomology/cup-product.md)
- [Simplicial set](../../simplicial-homotopy-theory/simplicial-set.md)
- [Front face](../../not-yet-classified/alexander-whitney/front-face.md)
- [Back face](../../not-yet-classified/alexander-whitney/back-face.md)
- [Bisimplicial alternating total complex](../../not-yet-classified/bisimplicial-alternating/bisimplicial-alternating-total-complex.md)
- [Filtered complexes](../../../CategoryTheory/homological-algebra/spectral-sequences/spectral-sequences-of-filtered-complexes/filtered-complexes.md): reverse chain and filtration indices for decreasing cochain filtrations.

## Proof depends on

- [Page cycles](../../../CategoryTheory/homological-algebra/spectral-sequences/spectral-sequences-of-filtered-complexes/page-cycles.md)
- [Page relations](../../../CategoryTheory/homological-algebra/spectral-sequences/spectral-sequences-of-filtered-complexes/page-relations.md)
- [Lifting a disk homotopy with prescribed boundary values](relative-disk-lifting.md)
- [Fibre monodromy and local coefficients](local-coefficient-monodromy.md)
- [Singular cohomology with local coefficients](../homology-cohomology/cohomology-with-local-coefficients.md)
- [Weak homotopy equivalences induce homology isomorphisms](../homology-cohomology/singular-homology/weak-equivalence-homology-isomorphism.md)
- [Integral homology equivalences of pairs preserve cohomology](../../not-yet-classified/excision/is-iso-relative-cohomology-pullback-of-i.md)
- [The homotopy sequence of a Serre fibration](../stable-homotopy-theory/unstable-to-stable-and-serre-finiteness/fibration-homotopy-long-exact-sequence.md)
- [The Eilenberg–Zilber theorem](../homology-cohomology/eilenberg-zilber-theorem.md)
- [The cohomology long exact sequence of a pair](../homology-cohomology/cohomology-long-exact-sequence-pair.md)
- [Cellular approximation relative to a subcomplex](../homotopy-theory/cellular-approximation-theorem.md)
- [Existence of universal covering spaces](../covering-spaces-and-quotient-coverings/exists-is-covering-map-simply-connected.md)
- [The cellular chain complex of a CW complex](../homology-cohomology/cellular-chain-complex.md)

## Sources

The filtered pairing and its comparison with the Serre pages are derived here. The references below are inherited as context only.

- Haynes Miller, [*Algebraic Topology II*, Chapter 4](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/9c132d351322990b96fa38d1e2701edf_MIT18_906S20_ch4.pdf), MIT 18.906, Spring 2020, §29, product structure and Theorem 29.2, p. 101, for the bisimplicial construction and total grading (not read; unverified).
- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://web.archive.org/web/20241207185242id_/https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), copy archived 7 December 2024, §1.2, Theorem 1.14, pp. 24–25, and calculation on p. 27, for the order of the base and fibre factors (not read; unverified).

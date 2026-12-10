# Classification of surfaces

## The closed unit disc

- [Closed unit disc in the complex plane](closed-unit-disc.md)
- [Boundary point of the unit disc at a real parameter](bdy-pt-of-real.md)

## Classification of surfaces

- [Gluing relation for the orientable normal form](orientable-rel.md)
- [Gluing relation for the non-orientable normal form](non-orientable-rel.md)
- [Classification of compact surfaces](classification-of-surfaces.md)

## Noncompact surfaces

- [Which ends carry genus?](which-ends-carry-genus.md)

## Why a closed surface in three-space is orientable

The [classification of compact surfaces](classification-of-surfaces.md) describes surfaces intrinsically. Inside $\mathbb R^3$ the nonorientable closed models do not occur: a closed nonorientable $n$-manifold cannot be embedded as a subspace of $\mathbb R^{n+1}$, so a closed nonorientable surface, the Klein bottle for instance, cannot be embedded in $\mathbb R^3$. Here *closed* means compact **without boundary**, and an embedding is a homeomorphism onto a subspace: an immersed surface with self-intersections does not meet the hypothesis.

The proof uses Alexander duality. If $K$ is a compact, locally contractible, nonempty, proper subspace of $S^n$, then

$$
\widetilde H_i(S^n\setminus K;\mathbb Z)\ \cong\ \widetilde H^{\,n-i-1}(K;\mathbb Z)\quad\text{for all } i.
$$

Viewing a compact, locally contractible subspace $X$ of $\mathbb R^n$ in the one-point compactification $S^n$, one deduces that $H_i(X;\mathbb Z)$ is $0$ for $i\geq n$ and torsionfree for $i=n-1$ and $n-2$. Only $X$ itself is assumed locally contractible, so the embedding need not be smooth or locally flat. On the other hand, if $M$ is a closed connected $n$-manifold, the torsion subgroup of $H_{n-1}(M;\mathbb Z)$ is trivial if $M$ is orientable and $\mathbb Z_2$ if $M$ is nonorientable. A surface is locally contractible, so a closed nonorientable surface in $\mathbb R^3$ would have a torsionfree first homology group containing $\mathbb Z_2$.

Reading. Frédéric Paulin, [*Topologie, analyse et calcul différentiel*, §1.2, p. 11](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=11), notes in passing that every compact surface contained in $\mathbb R^3$ is orientable. Allen Hatcher, [*Algebraic Topology*, §3.3](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=264), proves the embedding obstruction: Corollary 3.45 (Alexander duality, p. 255), Corollary 3.46 and the example following it (p. 256), and [Corollary 3.28](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=247) (p. 238).

## Expansion

Derived here, not stated by the cited sources: duality also gives the obstruction in degree two, through cohomology. Let $S\subset\mathbb R^3\subset S^3$ be a connected closed surface. The case $n=3$, $i=0$ of the duality above reads $H^2(S;\mathbb Z)\cong\widetilde H_0(S^3\setminus S;\mathbb Z)$, a free abelian group: ordinary $H_0$ has one generator for each path component, and reduced $H_0$ removes one generator. If $S$ were nonorientable, its [polygon model](non-orientable-rel.md) would give a cell structure with one vertex, $k\geq1$ loops and a single two-cell attached along $a_1^2\cdots a_k^2$. On integral cellular cochains the map from degree one to degree two is then $(m_1,\dots,m_k)\mapsto 2(m_1+\cdots+m_k)$, and there are no higher cells, so $H^2(S;\mathbb Z)=\mathbb Z/2\mathbb Z$, which has an element of order two. The argument applies component by component. Boundary matters: a Möbius band does embed in three-space.

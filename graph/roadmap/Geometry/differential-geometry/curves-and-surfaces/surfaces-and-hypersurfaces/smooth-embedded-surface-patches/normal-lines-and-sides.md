# Normal lines with and without a global choice of side

For an embedded smooth surface in oriented three-space the tangent projector is globally smooth, whether or not the surface admits a unit normal field. The local unit normals can be signed to agree on overlaps exactly when the surface is orientable. In particular a complementary side supplies the choice for a nonempty connected properly embedded surface without boundary.

## Proof depends on

- [Tangent projection for a surface given by one regular equation](regular-system-tangent-projector.md)

## Expansion


- With $A=DX$ of rank two, $P=A(A^TA)^{-1}A^T$ projects orthogonally onto the column plane. On a regular scalar level with derivative row $B$, the same operator is $I-B^T(BB^T)^{-1}B$. These expressions agree across charts and give a smooth global projector even in the absence of a global unit normal.
  See [Tangent projection for a surface given by one regular equation](regular-system-tangent-projector.md) for the scalar-level calculation; chart compatibility, surjectivity of the normal-line map, and the global orientation and separation arguments are separate steps.
- If $\nu$ is either local unit normal, $I-P=\nu\nu^T$; on the unit sphere this is $pp^T$ at $p$. More generally, for a nonempty compact smooth embedded hypersurface $M^n\subset\mathbb R^{n+1}$ without boundary, the map $x\mapsto(T_xM)^\perp$ to $\mathbb{RP}^n$ is smooth and onto. Local smooth unit normals represent the same projective point wherever they differ by sign. For each unit vector $v$, the height $x\mapsto v\cdot x$ attains a maximum on $M$; at any maximiser the normal line is $\mathbb R v$. For $n=2$ this gives every unoriented direction in three-space, without choosing a global unit normal.
- Under a chart transition $\phi$ the cross-product unit normal for $X\circ\phi$ differs from the one for $X$ at the corresponding point by $\operatorname{sgn}(\det D\phi)$. In oriented three-space, the surface admits an atlas with positive transition determinants exactly when the chart normals can be signed to glue to a global smooth unit normal.
- Given one global choice, all others are obtained by multiplying it by a sign constant on each connected component. A nonempty connected orientable surface has exactly two choices; a disconnected one has independent choices on its components if all are orientable.
- A single smooth defining function regular on its entire level supplies compatible local choices via its normalised gradient, also on disconnected levels. If instead a connected surface has a *constant* unit normal, the height in that direction is constant and the surface is contained in an affine plane.
- On a nonempty connected properly embedded smooth surface without boundary in $\mathbb R^3$, choose one of the two complementary components given by separation. The separation input here identifies the two local sides of a sufficiently small graph neighbourhood with distinct complementary components, not just two pieces of the chart. The smooth unit normals pointing into it therefore agree on overlaps. Such a surface cannot contain an embedded Möbius strip as a regular two-dimensional subsurface: restricting the normal would orient even the strip's interior, whereas a normal followed around its middle circle returns with opposite sign. An embedded open Möbius strip still has a smooth tangent projector. Conversely, a surface with a global normal need not separate space: the complement of an open planar disc is connected.

## Depends on

- [Recognising a sheet in a subset of space](recognising-a-sheet.md)
- [First-order contact and differentiation along a sheet](contact-and-velocity.md)
- [Reading lengths from a pair of parameters](length-in-parameters.md)

## Sources

- J. W. Robbin and D. A. Salamon, *Introduction to Differential Geometry*, 12 January 2011, [§2.2.1, Examples 2.9–2.13, pp. 88–89](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=96).
- A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7, [§8D, Claim 8.1, pp. 77–78](https://arxiv.org/pdf/2012.11814v7#page=78) (separation input); [§9F, pp. 88–89, especially Observation 9.12](https://arxiv.org/pdf/2012.11814v7#page=89).
- R. Sjamaar, *Manifolds and Differential Forms*, revised 2017, [§8.2, Propositions 8.8 and 8.10, pp. 106–107](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=112).
- F. Paulin, *Introduction topologique à la géométrie*, Orsay, 2025–2026, [Lemma 8.7, pp. 319–320](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=319).
- F. Paulin, *Géométrie différentielle élémentaire*, ENS, 2006–2007, [Exercise E.62, pp. 84 and 87](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=84).

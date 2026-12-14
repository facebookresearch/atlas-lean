# Refinement of hinged figures

For a hinged figure $A$, write $T(A)$ for the space obtained from the disjoint union of the pieces of $A$ by identifying the vertices in each hinge. A map $f:T(A)\to T(B)$ between the spaces of two hinged figures is a **refining map**, written $f:A\prec B$, and $A$ is a **refinement** of $B$, when it has these five properties.

- **Property 0.** $f$ is surjective onto the coarser figure: $f(T(A))=T(B)$.
- **Property 1.** $f$ is isometric and orientation-preserving on each piece of $A$, carrying it to a congruent subset of one piece of $B$ with the same orientation.
- **Property 2.** The interiors of the pieces of $A$ do not overlap in their images.
- **Property 3.** The cyclic order at each hinge is preserved: for a hinge $h$ of $A$ on pieces $P_1,\dots,P_p$ whose image $f(h)$ lies on pieces $Q_1,\dots,Q_q$ of $B$, only a cyclically consecutive block of the $P_i$ maps into each $Q_k$, in counterclockwise order around $f(h)$, and the blocks concatenate in order to the whole cyclic list.
- **Property 4.** No two hinges of $A$ cross topologically in $B$: for hinges $h,h'$ with $f(h)=f(h')$ and pieces $P,Q$ on $h$ and $P',Q'$ on $h'$, the induced cyclic order around the common image is neither $f(P),f(P'),f(Q),f(Q')$ nor $f(P),f(Q'),f(Q),f(P')$.

The definition asks nothing of [realizability](tree-like-and-chain-like-hinged-figures.md), so it applies to figures with no planar configuration at all. When $B$ is a single polygon, a refinement of $B$ is called a **hinged dissection** of that polygon.

## Depends on

- [Pieces and hinges of a hinged figure](../pieces-and-hinges-of-a-hinged-figure.md)

## Sources

- Abbott, Abel, Charlton, Demaine, Demaine and Kominers, [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), no. 1, 150–186, <https://doi.org/10.1007/s00454-010-9305-9>, read in the authors' version at <https://erikdemaine.org/papers/HingedDissections_DCG/paper.pdf>, the PDF dated 31 August 2010, whose numbering these locators follow: §2.2, the definition of a refining map with Properties 0 to 4 and the specialization to hinged dissections of polygons.

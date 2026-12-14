# Simulating a rooted subtree movement by refinement

Consider the rooted subtree movement of $(R,r)$ from $(S,s)$ to $(S,s')$, which transforms the hinged figure $F=(R,r)\vee(S,s)$ into $F'=(R,r)\vee(S,s')$, and let $G\prec F$. Then there is a hinged figure $H$ with $H\prec G$ and $H\prec F'$.

Taking a refinement $G$ of $F$ rather than $F$ itself is what lets the statement be applied again and again while only refining.

## Depends on

- [Refinement of hinged figures](refinement-of-hinged-figures.md)
- [Rooted subtrees and rooted subtree movements](rooted-subtrees-and-subtree-movements.md)

## Expansion

The source's proof of this lemma occupies all of §3.4 and builds its own machinery, none of which the graph carries: the free regions of §3.4.1, with the triangles $\Delta_\alpha(\ell)$ and circular sectors $\sphericalangle_\beta(P,r)$ reserved along edges and at vertices, and the lemma that a simple counterclockwise polygon admits such an angle and radius; the chains of §3.4.2; and the construction of §3.4.3. A good expansion states those in turn and then this lemma.

## Sources

- Abbott, Abel, Charlton, Demaine, Demaine and Kominers, [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), no. 1, 150–186, <https://doi.org/10.1007/s00454-010-9305-9>, read in the authors' version at <https://erikdemaine.org/papers/HingedDissections_DCG/paper.pdf>, the PDF dated 31 August 2010, whose numbering these locators follow: §3.2, Lemma 5, with the motivation of §3.3 and the proof of §3.4.

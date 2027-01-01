# A common static hinged dissection of equal-area polygons

Every nonempty finite family $P_1,\dots,P_n$ of simple planar polygons of equal area admits one hinged figure with a planar configuration tiling each polygon. The figure has the same pieces and hinges in all these configurations. This statement does not require a legal continuous motion between the configurations or that the hinge incidence graph be a path.

The pieces come from a common polygonal dissection of the family in which every piece is placed in every target by an orientation-preserving rigid motion. For each target, a spanning tree of the dual graph of the pieces as they tile that target gives a tree-like hinging, with one hinge at a shared vertex for each tree edge. Where two hinges would use the same vertex of a piece, add fresh collinear vertices along the shared edges first, so that every tree edge gets its own hinge. These hingings differ from target to target; a common refinement of them is a single hinged figure refining every target, and refinement carries planar configurations along, so that figure has a configuration tiling each polygon.

## Depends on

- [Simple polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md).
- [Refinement of hinged figures](refinement-of-hinged-figures.md)
- [Pieces and hinges of a hinged figure](../pieces-and-hinges-of-a-hinged-figure.md) and [planar configurations](../planar-configurations-of-a-hinged-figure.md).

## Proof depends on

- [A common refinement of tree-like hinged figures with the same pieces](common-refinement-of-hinged-figures.md)
- [Transitivity of refinement of hinged figures](transitivity-of-hinged-refinement.md)
- [The configuration induced by a refinement](configuration-induced-by-a-refinement.md)
- The Lowry–Wallace–Bolyai–Gerwien theorem in its orientation-preserving form, used without hinges to give the same set of pieces for all targets: polygons $P_1,\dots,P_n$ of equal area have a common decomposition into finitely many polygons $L_1,\dots,L_k$, each placed in every $P_i$ by an orientation-preserving rigid motion.

## Expansion

A good expansion adds a planned theorem page stating the Lowry–Wallace–Bolyai–Gerwien theorem in the orientation-preserving form this proof uses: equal-area simple polygons $P_1,\dots,P_n$ have a common dissection into finitely many polygons, each placed in every $P_i$ by an orientation-preserving rigid motion, with a source that states that form, and then links it here.

## Sources

- Abbott, Abel, Charlton, Demaine, Demaine and Kominers, [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), no. 1, 150–186, <https://doi.org/10.1007/s00454-010-9305-9>, read in the authors' version at <https://erikdemaine.org/papers/HingedDissections_DCG/paper.pdf>, the PDF dated 31 August 2010, whose numbering these locators follow: §3.2, Corollary 7 and its proof, p. 10, which cites the Lowry–Wallace–Bolyai–Gerwien theorem as "[Low14, Wal31, Bol33, Ger33, Fre97, p. 222]" for the common decomposition, and uses Theorem 6 and Lemma 3. §1, p. 1, recounts Wallace's question about cutting two polygons of equal area into pieces that are congruent in pairs, and Lowry's 1814 solution.

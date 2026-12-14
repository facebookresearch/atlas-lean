# A common dissection of equal-area polygons into orientation-preserved pieces

Let $P_1,\dots,P_n$ be simple planar polygons of equal area. Then there are finitely many simple polygons $L_1,\dots,L_k$ and, for each $i$, a tiling of $P_i$ by congruent copies of $L_1,\dots,L_k$ in which every copy is the image of its piece under an orientation-preserving rigid motion.

The Lowry–Wallace–Bolyai–Gerwien theorem gives the same conclusion with arbitrary congruences. The strengthening to orientation-preserving motions is what a hinged dissection needs, because the pieces of a hinged figure are oriented and a planar configuration places each piece by an orientation-preserving rigid motion.

## Depends on

- [Simple polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md).

## Proof depends on

None recorded yet; see `## Expansion`.

## Expansion

State and source this theorem. Two steps are wanted.

The first is the Lowry–Wallace–Bolyai–Gerwien theorem for a finite family: equal-area polygons have a common dissection into finitely many polygons, each placed in every $P_i$ by a congruence. Abbott et al. cite it for exactly this use, as "[Low14, Wal31, Bol33, Ger33, Fre97, p. 222]", and state it for two polygons; the finite family follows by dissecting each $P_i$ against a square of the same area and overlaying the $n$ dissections. No source read here states the finite-family form, and no page of the graph states the theorem in any form.

The second is the passage from congruences to orientation-preserving motions, which no source read here states either. It is derived here: cut each piece into triangles, each triangle into two right triangles by an altitude, and each right triangle into two isosceles triangles by the median to the hypotenuse. Every piece of the refinement is isosceles, hence has a mirror symmetry, so a reflected copy of it is also an orientation-preserving copy, and refining the common dissection this way makes every placement orientation-preserving.

## Sources

- T. G. Abbott, Z. Abel, D. Charlton, E. D. Demaine, M. L. Demaine and S. D. Kominers, [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), no. 1, 150–186, <https://doi.org/10.1007/s00454-010-9305-9>, read in the authors' version at <https://erikdemaine.org/papers/HingedDissections_DCG/paper.pdf>, the PDF dated 31 August 2010, whose numbering these locators follow: §1, p. 1, for Wallace's question whether two equal-area polygons "can be cut into a finite set of congruent polygonal pieces" and Lowry's 1814 solution; §3.2, the proof of Corollary 7, p. 10, which cites the theorem as "[Low14, Wal31, Bol33, Ger33, Fre97, p. 222]" and applies it to $P_1,P_2,\dots,P_n$. Neither passage states the orientation-preserving form.

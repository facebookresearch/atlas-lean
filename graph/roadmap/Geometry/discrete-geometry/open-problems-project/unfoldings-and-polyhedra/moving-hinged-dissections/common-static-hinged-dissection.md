# A common static hinged dissection of equal-area polygons

Every nonempty finite family of simple planar polygons of equal area admits one hinged figure with a planar configuration tiling each polygon. The figure has the same pieces and hinges in all these configurations. This statement does not require a legal continuous motion between the configurations or that the hinge incidence graph be a path.

## Depends on

- [Simple polygons](../../../../../ComputerScience/computational-geometry-and-graphics/planar-and-combinatorial-geometry/polygons-and-triangulations/part-03/simple-polygons.md).
- [Pieces and hinges of a hinged figure](../pieces-and-hinges-of-a-hinged-figure.md) and [planar configurations](../planar-configurations-of-a-hinged-figure.md).
- In a refinement, the finer pieces cover the coarser figure, with each fine piece mapped isometrically and with its orientation preserved into an original piece. The map respects the hinge order and noncrossing conditions. A legal placement of the coarser figure induces one of the finer figure.

## Proof depends on

- The Lowry–Wallace–Bolyai–Gerwien common dissection theorem, used without hinges to give the same set of pieces for all targets.
- Common refinement for hinged figures with the same pieces (Abbott et al., Theorem 6), which uses rooted subtree movements and their simulation by further refinements (Lemmas 4–5) and transitivity of refinement (Lemma 3).

For each target placement of the unhinged pieces, choose a spanning tree of their dual graph and put one hinge at a shared vertex for each tree edge. This produces a treelike hinging for each target. The hinge choices can differ between targets, so these treelike figures are not yet the required common figure. Theorem 6 refines them all to one hinged figure: along each combinatorial subtree move, Lemma 5 preserves the refinements already obtained while making the next hinging possible. Repeating this over the finite family and composing refining maps yields the common dissection. These subtree moves are steps in a construction of pieces and hinges, not continuous motions of a fixed figure.

## Sources

- Abbott et al., [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), §2.2, Lemmas 2–3, and §3.1–3.2, Lemmas 4–5, Theorem 6 and Corollary 7.

# Planar configurations of a hinged figure

A planar configuration places every piece of a [hinged figure](pieces-and-hinges-of-a-hinged-figure.md) in the plane by an orientation-preserving rigid motion. Vertices in one hinge go to one point. The interiors of distinct pieces are disjoint, and the counterclockwise order of the pieces at each hinge agrees with its cyclic list.

Distinct hinges may occupy the same point, but they may not cross there: two pieces from one hinge and two from the other must not alternate around that point. Thus contact along piece boundaries is not, by itself, an illegal overlap.

A continuous motion between two configurations is a continuous change of each piece's placement, starting and ending at the given placements, through configurations satisfying these conditions at every instant. Giving the two endpoint configurations alone does not give such a motion.

## Depends on

- [Pieces and hinges of a hinged figure](pieces-and-hinges-of-a-hinged-figure.md): the pieces, incident vertices and cyclic orders stay fixed.
- [Rigid motions](../../part-01/platonic-solids-and-regular-polytopes/isom.md): each piece moves without reflection or distortion.

## Proof depends on

These are the conditions on a placement and on a motion, not an assertion that a given figure has one.

## Sources

- Abbott et al., [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), §2.1 (the four conditions on a planar configuration) and §4 (continuous motion).

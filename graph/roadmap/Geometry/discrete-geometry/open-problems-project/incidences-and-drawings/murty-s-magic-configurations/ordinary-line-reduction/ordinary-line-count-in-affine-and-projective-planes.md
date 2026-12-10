# Ordinary-line counts in affine and projective planes

For a finite set $P\subseteq\mathbb R^2$, the affine ordinary-line count of $P$ equals the projective ordinary-line count of its image under $(x,y)\mapsto[x:y:1]$. Conversely, for a finite set $Q\subseteq\mathbb{RP}^2$, a projective transformation, induced by an invertible linear map on $\mathbb R^3$, can move all of $Q$ into this affine chart without changing the ordinary-line count. Ordinary lines in either plane are the lines containing exactly two points of the set. Both passages preserve whether the set is collinear.

## Depends on

- [Ordinary lines of a real projective point set](projective-ordinary-lines.md)
- [Ordinary lines of a finite planar point set](../../../../part-04/growth-of-the-number-of-ordinary-lines/ordinary-lines.md)
- [Projectivity and projective linear group](../../../../../affine-and-projective-geometry/projective-transformations-and-cross-ratio/projectivity-and-projective-linear-group.md)

## Proof depends on

- [Projective completion of an affine plane](../../../../../affine-and-projective-geometry/projective-spaces-and-incidence/projective-completion-of-an-affine-plane.md)
- [Collineations and semilinear isomorphisms](../../../../../affine-and-projective-geometry/projective-transformations-and-cross-ratio/collineation-and-semilinear-map.md)

## Expansion

Link the existence of a projective transformation moving a finite point set off the line at infinity, used in Green and Tao's “Projective geometry” passage.

Derived here, not stated by the cited sources: choose a line $x+ty+t^2z=0$ missing $Q$ by avoiding the finitely many real roots of the nonzero polynomial associated to each point $[x:y:z]\in Q$. Send this line to the line at infinity by a projective change of coordinates. Since all configuration points are in the resulting affine chart, the connecting projective lines restrict to connecting affine lines, with the same point incidences.

## Sources

- B. Green and T. Tao, [*On Sets Defining Few Ordinary Lines*](https://doi.org/10.1007/s00454-013-9518-9), Discrete Comput. Geom. 50 (2013), 409–468, §1, “Projective geometry” (pp. 412–413), on the embedding, projective invariance, and equivalence of the point-line incidence formulations.

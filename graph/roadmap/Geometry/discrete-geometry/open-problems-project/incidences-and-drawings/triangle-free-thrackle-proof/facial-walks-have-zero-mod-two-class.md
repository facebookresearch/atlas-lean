# Facial walks have zero mod-two homology class

Let $G$ be a finite, nonempty, simple, connected graph embedded without crossings in the real projective plane $P$. For every face of this embedding, the loop in $P$ traced by its facial walk has class zero in $H_1(P;\mathbb F_2)$, the first homology group with coefficients in the field of two elements. This includes the constant walk when $G$ consists of one vertex.

## Depends on

- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md), for the facial walk and its traversal convention.

## Proof depends on

- [Separating circles have zero mod-two class in the projective plane](projective-plane-circles-and-mod-two-class.md), in the annular-neighborhood case.
- The regular-neighborhood construction for a finite graph in a surface and homotopy invariance of homology.

Thicken the graph using a small disk at each vertex and a thin strip along each edge. The facial walk is obtained by following the boundary circle of this neighborhood on the face side and retracting the neighborhood onto the graph. Each side of an edge strip followed by the circle gives one traversal of that edge, including both traversals if the circle follows both sides. The circle has an annular neighborhood in $P$, so its class is zero. The retraction gives a homotopy in $P$ from the circle to the traced walk, which therefore also has class zero.

## Sources

- R. Fulek and J. Pach, *Thrackles: An Improved Upper Bound*, GD 2017 proceedings, LNCS 10692 (2018), §2, p. 161, the opening two paragraphs for facial walks and lengths counted with multiplicity, and the final sentence for the even-face consequence. The regular-neighborhood argument supplies the facial-walk step of that consequence (not read; unverified).

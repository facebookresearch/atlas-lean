# Polygonal chain distance on a glued surface

Let $S$ be a [paired-side quotient](paired-side-quotient.md) that is a connected surface without boundary, and let $q_i:P_i\to S$ be its face maps. For $x,y\in S$ take all finite chains of $k\ge1$ closed segments $[a_j,b_j]\subseteq P_{i_j}$ with

$$
q_{i_1}(a_1)=x,\qquad q_{i_k}(b_k)=y,\qquad
q_{i_j}(b_j)=q_{i_{j+1}}(a_{j+1})\quad(1\le j<k).
$$

The polygonal chain distance is the infimum over these chains of the sum of the Euclidean lengths in the individual faces:

$$
d_S(x,y)=\inf\left\{\sum_{j=1}^k\lVert b_j-a_j\rVert_2 : \text{the chain joins }x\text{ to }y\right\}.
$$

A segment may have equal endpoints. Switching representatives of the same quotient point costs nothing. The infimum does not require a minimizing chain.

## Depends on

- [A polyhedral surface from paired polygon sides](paired-side-quotient.md)
- [Closed segment in the plane](../../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/segment.md)
- [Greatest lower bound](../../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)

## Expansion

Check the source for the path class in the intrinsic distance. For the metric laws, separate existence of a finite chain from strict positivity between different classes.

## Sources

- I. Pak, *Lectures on Discrete and Polyhedral Geometry*.

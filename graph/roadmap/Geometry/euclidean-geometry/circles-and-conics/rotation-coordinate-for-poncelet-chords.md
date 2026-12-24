# A rotation coordinate for Poncelet chords

Let $C,D$ be Euclidean circles with centers $O_C,O_D$ and radii $R,r$, where $r>0$ and $|O_C O_D|+r<R$. Give the plane an orientation. On $C$ let $P$ select the first of the two other tangent endpoints in counterclockwise order from the starting point, with tangency to $D$.

There are a homeomorphism $h:C\to S^1$ and an angle $\theta$ such that

$$
h(P(x))=R_\theta(h(x))\qquad(x\in C),
$$

where $R_\theta$ acts on the unit circle. No rationality assumption on the angle is needed.

## Depends on

- [The two tangent choices on a Poncelet circle](poncelet-map-on-concentric-levels.md): place the origin at $O_C$ and restrict the map to $C$.
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md): specify the coordinate $h$.
- [Rotation through a prescribed angle](../angles/euclidean-affine-spaces/oriented-angles/plane-rotations/rotation-through-an-angle.md): give the action in this coordinate.

## Proof depends on

- [The Jacobian multiplier for the Poncelet map](poncelet-jacobian-multiplier.md): with $a=O_D-O_C$, the multiplier is positive on $|x|>|a|+r$.
- [A rotation criterion on circular level sets](rotation-on-circular-levels/rotation-criterion.md): apply the criterion with $F=P$, $b=|a|+r$ and the level of radius $R$.

## Sources

- A. Cima, A. Gasull and V. Mañosa, [*On Poncelet’s Maps*](https://arxiv.org/abs/0812.2588v1), *Computers & Mathematics with Applications* 60 (2010), 1457–1464, arXiv v1, §1, p. 2, and §4, pp. 11–12, application of Theorem 6 to nested ellipses, here circles.

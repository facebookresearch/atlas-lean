# Offsets and the path of curvature centres

Let $c(s)$ be a smooth regular plane curve parametrised by arclength. Write $T=c'$, take $N$ to be $T$ rotated a quarter turn to the left, and write $k$ for signed curvature. A point attached to this frame traces different tracks according to whether it lies on the tangent or on the normal. The normal distance that makes the track momentarily stationary picks out the centre of the circle that best fits the curve there.

## Expansion

- Distinguish the fixed unit displacement of $c+T$ from the displacement of an involute, which varies with the length of string unwound.
- Zero velocity of a parallel need not give a cusp: a counterclockwise unit circle at signed offset $d=1$ collapses to its center.
- On a compact arc $[a,b]$, the parallel has length $\int_a^b |1-dk(s)|\,ds$, including parameters of zero speed. If $|d|\max_{s\in[a,b]}|k(s)|<1$, the formula reduces to $L(c)-d\int_a^b k(s)\,ds$. The counterclockwise unit circle with $d=2$ shows why the latter formula does not hold for arbitrary $d$.
- Among unoriented circles and lines through $c(s)$, show that exactly one has distance from $c(s+h)$ equal to $o(h^2)$ as $h\to0$. Identify it with the model that matches the tangent and signed curvature: the circle of center $c(s)+N(s)/k(s)$ and radius $1/|k(s)|$ if $k(s)\ne0$, and the tangent line with no finite center if $k(s)=0$.
- Inversion in a circle of positive radius preserves this contact model as a generalized circle when the contact point is not the pole. Take the closure of the image of the model with the pole omitted: a circle through the pole becomes a line, a line missing the pole becomes a circle through the pole, and a line through the pole remains a line. When the original center can be inverted and the image model is a circle, the image center need not equal the inverse of the original center.
- Where $k>0$ and $k'\ne0$, put $e=\operatorname{sign}((1/k)')$. In increasing $s$, the evolute has unit tangent $eN$, left unit normal $-eT$, curvature magnitude $k^3/|k'|$, and arclength element $|(1/k)'|\,ds$.

## Depends on

- [Velocity in the Euclidean plane](../hopf-s-umlaufsatz/velocity.md)
- [Signed curvature of the tangent angle in arclength](../hopf-s-umlaufsatz/signed-curvature.md)

## Proof depends on


- [Length as the integral of speed, including zero speed](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)
- [Speed and length of the unit tangent track](unit-tangent-track-length.md)
- [Velocity of a fixed normal offset](fixed-normal-offset-velocity.md)
- [The circle or line with matching signed curvature](constant-curvature-contact-model.md)
- [Velocity of the evolute](evolute-velocity.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §6A, Ex. 6.1, p. 55; §§6C–E, Ex. 6.7 through Ex. 6.12, pp. 59–62; semisolutions pp. 191–192. The signed displacement and the geometric radius differ when the centre is on the right.
- A. Petrunin and S. Zamora Barrera, [“Moon in a Puddle and the Four-Vertex Theorem”](https://par.nsf.gov/servlets/purl/10421091), *American Mathematical Monthly* 129 (2022), proof of Theorem 2, p. 478 (inversion preserves contact order away from its pole).

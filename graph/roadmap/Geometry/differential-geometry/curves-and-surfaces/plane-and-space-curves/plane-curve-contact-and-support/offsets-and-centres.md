# Offsets and the path of curvature centres

Let $c(s)$ be a smooth regular plane curve parametrised by arclength. Write $T=c'$, take $N$ to be $T$ rotated a quarter turn to the left, and write $k$ for signed curvature. A point attached to this frame traces different tracks according to whether it lies on the tangent or on the normal. The normal distance that makes the track momentarily stationary picks out the centre of the circle that best fits the curve there.

## Expansion

- The point one unit ahead on the tangent, $c+T$, has speed $\sqrt{1+k^2}$. On a compact arc its track is at least as long as the original arc and at least as long as $\int |k|\,ds$. Here the tangent displacement is fixed; on an involute it varies with the distance unwound.
- For a fixed signed normal distance $d$, the parallel $c_d=c+dN$ has velocity $(1-dk)T$. Its tangent direction agrees with $T$ for $dk<1$, reverses for $dk>1$, and its velocity vanishes for $dk=1$. Vanishing alone does not give a cusp: a circle can collapse to one point.
- On a compact arc the parallel has length $\int |1-dk|\,ds$, including parameters of zero speed. If $|d|\max |k|<1$, this becomes $L(c)-d\int k\,ds$; a counterclockwise unit circle with $d=2$ shows why the latter expression cannot hold for every $d$.
- Of all unoriented circles and lines through $c(s)$ there is exactly one for which the distance from $c(s+h)$ to the model is $o(h^2)$. For $k(s)\ne0$ it has centre $C=c+N/k$ and **positive** radius $1/|k|$; for $k(s)=0$ it is the tangent line and has no finite centre. Each model can be traversed with the curve's tangent and signed curvature at contact.
- Inversion in a circle of positive radius preserves this contact model as a generalised circle, provided the contact is not the pole. Take the completion of the image when needed: a circle through the pole becomes a line, a line missing the pole becomes a circle through it, and a line through it remains a line. The centre of an image circle need not be the inverse of the old centre.
- The evolute is the path $C(s)$ where $k\ne0$. Unlike the parallel with fixed $d$, its normal displacement varies: $C'=(1/k)'N$. It is regular exactly where $k'\ne0$ on this domain.
- For $k>0$ and $k'\ne0$, put $e=\operatorname{sign}((1/k)')$. The evolute traversed in increasing $s$ has unit tangent $eN$, left normal $-eT$, and curvature magnitude $k^3/|k'|$; its own arclength element is $|(1/k)'|\,ds$.

## Depends on

- [Velocity in the Euclidean plane](../hopf-s-umlaufsatz/velocity.md)
- [Signed curvature of the tangent angle in arclength](../hopf-s-umlaufsatz/signed-curvature.md)

## Proof depends on

- [Length as the integral of speed, including zero speed](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §6A, Ex. 6.1, p. 55; §§6C–E, Ex. 6.7 through Ex. 6.12, pp. 59–62; semisolutions pp. 191–192. The signed displacement and the geometric radius differ when the centre is on the right.
- A. Petrunin and S. Zamora Barrera, [“Moon in a Puddle and the Four-Vertex Theorem”](https://par.nsf.gov/servlets/purl/10421091), *American Mathematical Monthly* 129 (2022), proof of Theorem 2, p. 478 (inversion preserves contact order away from its pole).

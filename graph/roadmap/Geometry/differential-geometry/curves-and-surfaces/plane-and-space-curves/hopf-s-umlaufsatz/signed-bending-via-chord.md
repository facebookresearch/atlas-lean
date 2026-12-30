# Signed bending through the chord direction

Let $\gamma:[a,b]\to\mathbb R^2$, with $a<b$, be a smooth unit-speed arc in the oriented Euclidean plane, with distinct endpoints and one-sided endpoint velocities. Let $T(s)=\gamma'(s)$, let $w$ be the unit vector from $\gamma(a)$ to $\gamma(b)$, and suppose its signed curvature $k$ satisfies $\int_a^b|k(s)|\,ds<\pi$. Then neither endpoint tangent is opposite to $w$. For nonopposite unit vectors $u,v$, write $\angle(u,v)$ for the unique angle in $(-\pi,\pi)$ rotating $u$ to $v$, positive counterclockwise. The signed bending satisfies the real equality

$$\int_a^b k(s)\,ds = \angle(T(a),w)+\angle(w,T(b)).$$

The equality is not merely modulo $2\pi$.

## Depends on

- [Euclidean plane for the Umlaufsatz](plane.md)
- [Velocity of a plane curve](velocity.md)
- [Signed curvature](signed-curvature.md)
- [Signed bending at arbitrary speed](bending-at-arbitrary-speed.md)

## Proof depends on

- [Absolute curvature bounds the two chord endpoint angles on a short arc](chord-endpoint-angle-bound.md)
- [Tangent-angle lift](is-tangent-angle-lift.md)
- [Total signed curvature of a tangent-angle lift](total-curvature.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, What is differential geometry? Curves and surfaces, arXiv lecture notes (2025), arXiv:2012.11814v7, §6C, proof of Proposition 6.5, p. 58, the equality following (6).

# Absolute curvature bounds the two chord endpoint angles on a short arc

Let $\gamma:[a,b]\to\mathbb R^2$, with $a<b$, be a smooth unit-speed arc in the oriented Euclidean plane, with distinct endpoints and one-sided endpoint velocities. Write $T(s)=\gamma'(s)$, let $k(s)$ be its signed curvature, and let $w=(\gamma(b)-\gamma(a))/\|\gamma(b)-\gamma(a)\|$. For unit vectors $u,v$, define their unsigned angle by $d(u,v)=\arccos(u\cdot v)\in[0,\pi]$. If $\int_a^b |k(s)|\,ds<\pi$, then $d(T(a),w)+d(w,T(b))\le\int_a^b |k(s)|\,ds$.

## Depends on

- [Euclidean plane for the Umlaufsatz](plane.md)
- [Velocity of a plane curve](velocity.md)
- [Signed curvature](signed-curvature.md)

## Proof depends on

- [Tangent-angle lift](is-tangent-angle-lift.md)
- [Total signed curvature of a tangent-angle lift](total-curvature.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, What is differential geometry? Curves and surfaces, arXiv lecture notes (2025), arXiv:2012.11814v7, §4B, Chord Lemma 4.2, p. 42 (restricted to plane arcs of absolute curvature less than π); §6B, Corollary 6.3, p. 56, and §6C, p. 57, for the tangent-angle lift and curvature formulas.

# The region bounded by reciprocal parabola secants

Let $S=\{1/n:n=1,2,\ldots\}$. The convex hull $R$ of $(0,0)$ and all $(s,s^2)$ with $s\in S$ is the compact region of the plane described by $0\le x\le 1$ and

$$
L(x)\le y\le x,\qquad L(0)=0,\qquad
L(x)=\frac{(2r+1)x-1}{r(r+1)}\quad\text{for }\frac1{r+1}\le x\le\frac1r,\quad r=1,2,\ldots .
$$

In particular $y\ge x^2$ on $R$. On each interval, $L$ is the line through the two corresponding points of the parabola. The agreed endpoint values make $L$ well defined.

## Proof sketch

The successive secants have increasing slopes from left to right, so $L$ is convex, including at $0$ by continuity. The resulting strip is convex and contains the generating points. Conversely, at each $x>0$ the lower endpoint is an interpolation of two consecutive generators, and the upper endpoint lies on the segment from $(0,0)$ to $(1,1)$. Every point between them belongs to the convex hull. The secants lie above the parabola by convexity of the square function. The generating set is compact because its only accumulation point, $(0,0)$, is included; its convex hull is therefore compact in the plane.

## Proof depends on

- [Convex hull of a compact set is compact](../../../../Geometry/convex-geometry/exposed-and-extreme-faces/straszewicz-s-theorem/convex-hull-of-compact.md)

## Sources

- G. Blekherman, A. Raymond and F. Wei, “Undecidability of polynomial inequalities in weighted graph homomorphism densities”, *Forum of Mathematics, Sigma* 12 (2024), e40, [doi:10.1017/fms.2024.19](https://doi.org/10.1017/fms.2024.19), pp. 5, 7, 9: §1.1.1, Figure 2, Lemma 2.9 and Definition 2.13. The introduction includes the origin in the generating set, as required for the compact region described by the inequalities.

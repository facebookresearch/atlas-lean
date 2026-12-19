# When a geodesic on a convex graph can meet itself

A smooth convex height graph can have flat pieces, but a nonconstant geodesic on it cannot be periodic: a periodic convex height would be constant and the normal acceleration would then vanish. A second visit with a *different* velocity is not periodic motion. When can it occur? Here simplicity means that distinct parameter values on an interval give distinct points, not merely that the velocity never vanishes.

## Expansion


- On the graph of a smooth convex $m$-Lipschitz function on the whole plane, every unit-speed geodesic is injective if $2m\le\pi$; in particular $m=3/2$ suffices (Exercise 15.26). This slope range is also contained in the inclusive range of Exercise 17.7. Indeed the slope estimate gives ambient turn $\Phi\le2m$ on every compact subarc, whereas a smooth regular arc returning to its starting point needs $\Phi>\pi$. There is no corner added at its endpoints in this comparison.
- On the regular part of $z=m\sqrt{x^2+y^2}$, one turn about the axis identifies developed polar angles differing by $\beta=2\pi/\sqrt{1+m^2}$. A developed straight line at positive distance $d$ from the origin has polar radius $d/\cos u$ for $-\pi/2<u<\pi/2$. If $m>\sqrt3$, the two points at $u=\pm\beta/2$ therefore project to the same point of the cone. Their radial velocities have opposite signs: this is a self-intersection of a regular geodesic, not a periodic geodesic or a path through the apex.
- For each such $m$, including $m=2$, the crossing occurs on a **smooth entire** convex $m$-Lipschitz graph as well. Round the tip inside a radius smaller than the minimum horizontal radius of the developed line's lift: take a smooth nondecreasing radial derivative that is zero near zero and equals $m$ outside that radius, and fix the additive constant to match the cone there. The radial profile is convex and nondecreasing, so its graph function is convex. The lifted path and its crossing lie wholly in the unchanged sheet.
- For the small-slope argument in the first bullet, set $\theta=\pi/2$ in the [sharp chord bound from total curvature](sharp-chord-bound-from-total-curvature.md), where $\theta$ is half the allowed total turn. This gives positive endpoint distance for every nontrivial subarc with ambient turn at most $\pi$, without adding a corner at the join.

The sharp sufficient slope for the entire smooth graph is $\sqrt3$, including equality (Petrunin–Zamora Barrera, Exercise 17.7). The turning estimate alone does not give that endpoint. The cone construction explains the failure above it. Exercise 17.7 instead compares the Gaussian curvature enclosed by a simple geodesic subloop with the area of the cap containing the graph normals; this is a separate argument for the inclusive endpoint.

## Depends on

- [Local geodesic motion at a specified speed](../../metric-geometry/geodesics-in-metric-spaces/local-and-closed-geodesics/is-geodesic-on-with-speed.md) (in the induced length metric)
- [Curvature of a regular space curve](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/f-ry-milnor-theorem/curvature.md) (at unit speed this is the norm of the acceleration)

## Proof depends on

The small-slope criterion uses two estimates on compact arclength intervals: Usov's bound on the turn of a geodesic on a convex graph (Petrunin–Zamora Barrera, Theorem 15.24), and the strict lower bound for the turn of a regular arc with a repeated position (Exercise 3.22(b)).

- [Length as the integral of speed](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md) (applied to the unit tangent in these two estimates)
- [The sharp chord bound from total curvature](sharp-chord-bound-from-total-curvature.md) (at total curvature at most $\pi$, the endpoints of a nontrivial smooth arc are distinct)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), Exercises 3.22(b) and 4.6, pp. 38, 43 (the strict return inequality); §§15F–G, pp. 131–132, especially Exercise 15.26, with semisolutions pp. 201–202 (slope, injectivity and rounding); Exercise 14.1, p. 118, for cone development, and Exercise 17.7, p. 141, for the sharp sufficient slope.

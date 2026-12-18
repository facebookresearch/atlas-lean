# Strict viewing length bound on an arc

Let $c:[a,b]\to\mathbb R^3$ be a smooth regular arc with $a<b$, and let $o\notin c([a,b])$. The spherical path $U(t)=(c(t)-o)/\|c(t)-o\|$ satisfies

$$L(U)<\Phi(c)+\pi,$$

where $L$ is length with multiplicity and $\Phi(c)=\int\kappa\,ds$ is total curvature in arclength $s$.

## Depends on

- [Bending along arcs and across joints](joints.md)
- [Angle metric on the unit sphere](../../../../euclidean-geometry/solid-and-spherical/spherical-geometry/spherical-metric-and-its-isometries/sphere-angle-metric-space.md)

## Proof depends on

- [Viewing length with endpoint angles](viewing-length-with-endpoint-angles.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Gronwall inequality in integral form](../../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

Address equality in the endpoint estimate when the initial and terminal angles are $\pi$ and $0$. In unit speed, write $y=\pi-\alpha$ for the supplement of the angle between the viewing direction and the forward tangent. With $m=\min_s\|c(s)-o\|$, derive $y'\le y/m$ almost everywhere under the equality hypothesis and apply integral Gronwall from $y(0)=0$.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), §3E, Exercise 3.13, p. 32, and the differential estimate in its semisolution, p. 188.

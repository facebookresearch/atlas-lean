# Parametrising a small distance circle by its initial directions

Let $p$ be a point of a smooth embedded surface $S\subset\mathbb R^3$ without boundary, with the induced metric. Write $d_S$ for the infimum of the Euclidean lengths of continuous paths in $S$ joining two points, with value $+\infty$ if there is no such path. Choose an orthonormal basis $e_1,e_2$ of $T_pS$. For $\theta\in\mathbb R/(2\pi\mathbb Z)$, set

$$
v(\theta)=\cos\theta\,e_1+\sin\theta\,e_2,\qquad
X(r,\theta)=\exp_p(r v(\theta)).
$$

Here $X(r,\theta)$ is the point at time $r$ of the unit-speed geodesic starting at $p$ with velocity $v(\theta)$.

There is an $\epsilon>0$ such that for every $0<r<\epsilon$ the map $\theta\mapsto X(r,\theta)$ is a smooth embedding with image exactly

$$
C_r(p)=\{q\in S:d_S(p,q)=r\}.
$$

Thus one turn of the initial direction traces the whole level once. No completeness of $S$ or planarity of the level is assumed.

## Depends on

- [Smooth embedded surface patches](../smooth-embedded-surface-patches/recognising-a-sheet.md)
- [The induced inner product](../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/first-fundamental-form-of-a-surface.md)
- [The induced length distance](../../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md)
- [Geodesics on an embedded surface](tangent-acceleration.md)
- [The exponential and the radial geodesic](../../../differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/normal-coordinates/time-one-domain.md)

## Proof depends on

- [The differential at zero and normal neighbourhoods](../../../differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/normal-coordinates/differential-at-zero.md)
- [Radial length bound for all continuous rectifiable competitors](rectifiable-radial-bound.md)
- [Distance from the centre for piecewise smooth competitors](../../../differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/radial-minimisation/distance-from-the-centre.md)
- [The length distance dominates chord distance](../../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/edist-le-induced-length-edist.md)
- [Shortest subarcs in a surface patch](energy-and-short-arcs.md)
- [The graph equation for geodesics](graph-and-mirror-paths.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §2G, p. 24 (length distance), §§15B–E, Proposition 15.6, Observation 15.9, Proposition 15.10 and Corollary 15.14, pp. 124–129 (geodesics and metric balls), and §18A, Observation 18.1, p. 149 (regularity and uniqueness modulo a turn).
- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=354), Exercise E.96, p. 354 (smoothness of the small distance circle, posed as an exercise).

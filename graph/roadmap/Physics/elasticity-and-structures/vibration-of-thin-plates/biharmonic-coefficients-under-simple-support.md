# Biharmonic coefficients under simple support

On $R=[0,a]\times[0,b]$ with $a,b>0$ let $W\in C^4(R)$ be real, with derivatives extending continuously from the interior. Assume $W=0$ on the boundary and, for a fixed real $\nu$,

$$
W_{xx}+\nu W_{yy}=0\quad(x=0,a),\qquad
W_{yy}+\nu W_{xx}=0\quad(y=0,b).
$$

Then $\Delta W=0$ on every edge, where $\Delta=\partial_x^2+\partial_y^2$. For $m,n\ge1$ integers set $S_{mn}=\sin(m\pi x/a)\sin(n\pi y/b)$ and $q_{mn}=(m\pi/a)^2+(n\pi/b)^2$. One has

$$
\int_R (\Delta^2 W)S_{mn}\,dx\,dy=q_{mn}^2\int_R W S_{mn}\,dx\,dy.
$$

No interior vibration equation is assumed.

## Depends on

- [Kirchhoff plate with four simply supported edges](kirchhoff-plate-with-four-simply-supported-edges.md): classical profiles and edge conditions.
- [Sine modes of a simply supported rectangular plate](sine-modes-of-a-simply-supported-rectangular-plate.md): the indexed family and frequency convention.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): the two spatial coordinates use the Euclidean metric.
- [Continuous derivatives up to the boundary](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): the convention for $C^4(R)$ and the moment traces.

## Proof depends on

- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Green boundary form for a second-order expression on an interval](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/formal-adjoints-and-endpoint-conditions/green-boundary-form-for-a-second-order-interval-expression.md): integration by parts along coordinate intervals, with real functions and the second derivative.
- [Second derivative of a Dirichlet sine eigenfunction](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md)
- The fundamental theorem of calculus along parallel segments and passage to the limit under uniform convergence.

## Expansion

Check the source for the edge conventions. Pass the tangential derivatives to the edge using integral identities. Apply the second-order boundary formula first to $\Delta W$ and then to $W$.

## Sources

- A. W. Leissa, *Vibration of Plates*, NASA SP-160 (1969), for the separated modes only.

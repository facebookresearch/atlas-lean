# The height of a geodesic on a locally convex graph is convex

Let $U\subset\mathbb R^2$ be open and let $f:U\to\mathbb R$ be smooth with positive semidefinite Hessian at each point, meaning $D^2f(x)[v,v]\ge 0$ for every $x\in U$ and $v\in\mathbb R^2$. Let $c(s)=(u(s),z(s))$ be a unit-speed geodesic on the graph $z=f(u)$, defined on a real interval, with primes denoting derivatives with respect to arclength $s$. Then its height is convex, with

$$z''(s)=\frac{D^2f(u(s))[u'(s),u'(s)]}{1+\|\nabla f(u(s))\|^2}\ge 0.$$

Here $D^2f(x)$ is the bilinear second derivative, and the gradient and norm are Euclidean.

## Depends on

- [Testing acceleration in the tangent plane](tangent-acceleration.md)

## Proof depends on

- [Paths on graphs and in mirrors](graph-and-mirror-paths.md)

## Sources

- A. Petrunin and S. Zamora Barrera, What is differential geometry?: curves and surfaces, arXiv lecture notes (2025), arXiv:2012.11814v7, §15F, Lemma 15.20, p. 131; §15B, proof of Lemma 15.7, p. 125, for the graph equation.

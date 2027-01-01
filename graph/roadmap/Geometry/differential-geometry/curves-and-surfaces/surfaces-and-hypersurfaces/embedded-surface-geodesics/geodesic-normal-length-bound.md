# The normal curve bounds the total curvature of a geodesic

Let $a<b$ be real and let $c:[a,b]\to M$ be a smooth unit-speed geodesic on a smooth embedded surface $M\subset\mathbb R^3$. Let $n:[a,b]\to\mathbb R^3$ be smooth, with $n(s)$ a unit vector perpendicular to the tangent plane of $M$ at $c(s)$. With the Euclidean inner product and norm, one has

$$\|c''(s)\|=|\langle c''(s),n(s)\rangle|=|\langle c'(s),n'(s)\rangle|\le \|n'(s)\|.$$

Consequently, the total curvature $\Phi(c)=\int_a^b\|c''(s)\|\,ds$ is at most $L(n)$, the length of the parametrized normal curve, defined as the supremum of its chord sums over finite partitions of $[a,b]$. No convexity assumption is required.

## Depends on

- [Testing acceleration in the tangent plane](tangent-acceleration.md)

## Proof depends on

- [Length of a $C^1$ curve](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Sources

- A. Petrunin and S. Zamora Barrera, What is differential geometry?: curves and surfaces, arXiv lecture notes (2025), arXiv:2012.11814v7, §15G, Exercise 15.23, p. 131 and semisolution p. 201.

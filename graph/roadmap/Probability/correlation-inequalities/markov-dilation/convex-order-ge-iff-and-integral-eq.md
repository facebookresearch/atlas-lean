# The convex order through concave functions, and its barycenters

Let $k \ge 1$, let
$K \subset \mathbb{R}^k$ be a nonempty compact convex set, and let $\mu$ and $\nu$ be Borel
probability measures on $K$. Then:

1. $\mu \succeq_{\mathrm{cx}} \nu$, that is, $\int_K \phi \, d\mu \ge \int_K \phi \, d\nu$ for
   every continuous convex function $\phi \colon K \to \mathbb{R}$, holds if and only if
   $\int_K \psi \, d\mu \le \int_K \psi \, d\nu$ for every continuous concave function
   $\psi \colon K \to \mathbb{R}$;
2. if $\mu \succeq_{\mathrm{cx}} \nu$, then $\mu$ and $\nu$ have the same barycenter:
   $\int_K z \, \mu(dz) = \int_K z \, \nu(dz)$.

## Sources

- derived here, for the convex order of P. Cartier, J. M. G. Fell and P.-A. Meyer, *Comparaison des mesures portées par un ensemble convexe compact*, Bull. Soc. Math. France 92 (1964), 435–445, Theorem 1 (p. 437), which is stated there for positive Radon measures on a compact convex subset of a locally convex space.

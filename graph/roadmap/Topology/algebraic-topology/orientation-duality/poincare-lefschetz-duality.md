# Poincaré–Lefschetz duality

Let $M$ be a compact $R$-oriented $n$-manifold with boundary, where
$R$ is a commutative ring with unit. Capping with its relative fundamental
class gives $R$-module isomorphisms, for $0\leq k\leq n$,

$$
H^k(M;R)\xrightarrow{\ \cong\ }H_{n-k}(M,\partial M;R),
\qquad
H^k(M,\partial M;R)\xrightarrow{\ \cong\ }H_{n-k}(M;R).
$$

The two arrows use different cap pairings: the absolute cohomology
pairing leaves the boundary in the homology target, while the relative
cohomology pairing removes it. For empty boundary these specialize to
ordinary Poincaré duality.

## Depends on

- [The relative fundamental class](relative-fundamental-class.md)
- [Relative cap pairings](relative-cap-product.md)
- [Relative singular homology](../homology-cohomology/singular-homology-theory/singular-homology/relative-homology.md)
- [Relative singular cohomology](../homology-cohomology/singular-cohomology-and-cup-products/relative-cohomology.md): one cap map starts with the cohomology of the pair.
- [Singular cohomology with coefficients](../homology-cohomology/singular-cohomology-and-cup-products/singular-cohomology-coefficients.md)

## Proof depends on

- [The cohomology long exact sequence of a pair](../homology-cohomology/singular-cohomology-and-cup-products/cohomology-long-exact-sequence-pair.md): compare it by capping to the homology sequence at the boundary.
- [Long exact sequence of a pair in singular homology](../homology-cohomology/singular-homology-theory/singular-homology/homology-long-exact-sequence-pair.md): its lift-and-boundary formula is the integral model for the comparison.

## Expansion

Use a boundary collar to identify relative cohomology with compactly
supported cohomology of the interior, and apply Poincaré duality for
manifolds without boundary with compact supports. For the other cap map,
compare the long exact sequences with duality on the boundary and apply
the five lemma. Construct the homology sequence with coefficients in
$R$ by using the split inclusion of the boundary chains in each degree.
The comparison needs the result that the connecting
map sends the relative fundamental class to the boundary fundamental
class, with the induced orientation.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §3.3, Theorem 3.43, taking one piece of the indicated boundary decomposition empty.

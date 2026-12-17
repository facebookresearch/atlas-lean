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
- [Relative singular homology](../homology-cohomology/singular-homology/relative-homology.md)
- [Relative singular cohomology](../homology-cohomology/relative-cohomology.md): one cap map starts with the cohomology of the pair.
- [Singular cohomology with coefficients](../homology-cohomology/singular-cohomology-coefficients.md)

## Proof depends on


- [The cohomology long exact sequence of a pair](../homology-cohomology/cohomology-long-exact-sequence-pair.md): compare it by capping to the homology sequence at the boundary.
- [Long exact sequence of a pair in singular homology](../homology-cohomology/singular-homology/homology-long-exact-sequence-pair.md): its lift-and-boundary formula is the integral model for the comparison.
- [The boundary of a compact topological manifold has a collar](compact-manifold-boundary-collar.md)
- [Relative cohomology of a compact manifold as compactly supported cohomology of its interior](collar-compact-support-cohomology.md)
- [Boundary of a singular chain capped with a cochain](../homology-cohomology/part-01/cap-product-boundary-formula.md)
- [Poincaré duality for noncompact manifolds: H^k_c(M; R) ≅ H_{n−k}(M; R) for an R-oriented n-manifold M](poincare-duality-noncompact.md)
- [Poincaré duality: for a closed R-oriented n-manifold M, α ↦ [M] ⌢ α is an isomorphism H^k(M; R) → H_{n−k}(M; R)](poincare-duality-theorem.md)

## Expansion

Identify $H^k(M,\partial M;R)$ with $H_c^k(M\setminus\partial M;R)$ by the collar comparison and apply compactly supported Poincaré duality on the interior. Verify that the resulting map agrees with capping by the relative fundamental class, using the homology isomorphism induced by inclusion of the interior.

For the cap map from absolute cohomology, construct the homology long exact sequence over $R$ from the inclusion of boundary chains, split in every degree by the $R$-linear projection retaining precisely the simplices whose images lie in $\partial M$. Show that the connecting homomorphism takes the relative fundamental class of $M$ to the fundamental class of $\partial M$ for the induced boundary orientation. Compare the cohomology and homology long exact sequences by cap product, checking the signs in the connecting squares using the chain boundary identity. Apply closed Poincaré duality on the boundary and the five lemma. When the boundary is empty, both cap maps are the ordinary closed-manifold duality map.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §3.3, Theorem 3.43, taking one piece of the indicated boundary decomposition empty.

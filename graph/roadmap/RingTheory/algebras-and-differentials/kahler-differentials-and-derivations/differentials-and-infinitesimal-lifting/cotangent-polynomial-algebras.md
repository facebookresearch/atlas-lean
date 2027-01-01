# The cotangent complex of a polynomial algebra

For a commutative ring $R$, a set $J$ and $A=R[X_j\mid j\in J]$, what
is the entire cotangent complex $L_{A/R}$, not just its zeroth homology?

## Expansion

1. How can one compare the constant simplicial algebra on $A$ with the
   free simplicial resolution over $R$? What are the normalized terms
   of the corresponding differential modules in positive degrees?
2. Does the augmentation give an isomorphism to $\Omega_{A/R}[0]$ in
   the derived category, and how would its degree-zero map identify
   the lifted differentials of the variables with the vectors $dX_j$?
3. How do the computation and the coordinate description handle both
   the empty set and an infinite set of generators?

## Depends on

- [The augmentation on zeroth cotangent homology](cotangent-augmentation.md)
- [A basis of polynomial differentials](../k-hler-differentials/basis-of-polynomial-differentials.md)
- [Polynomial resolution data](../../../../AlgebraicGeometry/not-yet-classified/geometric-cotangent-complex/polynomial-resolution.md)

## Proof depends on

- [Comparison of polynomial cotangent models](cotangent-model-comparison.md)
- [Normalization and the alternating face complex](moore-normalization.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `KaehlerDifferential.mvPolynomialBasis` and `KaehlerDifferential.mvPolynomialBasis_repr_D_X`, for the basis of ordinary differentials, not the higher homology.

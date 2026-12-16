# Linearity of origin-preserving biholomorphisms of bounded circular domains

Let $U,V\subseteq\mathbb C^n$ be bounded circular domains, both containing zero. If $f:U\to V$ is holomorphic with a holomorphic two-sided inverse and $f(0)=0$, then $f$ on $U$ is the restriction of a complex linear map. Neither domain need be a ball.

## Depends on

- [Linear map](../../../../../../Algebra/modules/linear-map.md)
- [Circular domains in complex coordinate space](circular-domain.md)
- [Fréchet derivative at a point](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Holomorphic maps of several complex variables are analytic](../../../../../../Analysis/complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md): gives the analytic expansion at the fixed point.
- [Identity at a fixed point with identity differential](identity-at-a-fixed-point.md): for every real angle the automorphism $z\mapsto f^{-1}(e^{-i\theta} f(e^{i\theta} z))$ fixes zero with identity derivative.
- [Chain rule for Jacobian matrices](../../../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): apply the chain rule in real coordinates to the composition of complex linear differentials; the scalar rotations cancel.
- [Taylor Homogeneous Part](../../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/taylor-homogeneous-part.md): rotation by one common phase multiplies the homogeneous term of degree $j$ by $e^{ij\theta}$.
- [Taylor Map injective](../../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/taylor-map-injective.md): equality of convergent germs is tested by the Taylor coefficients; comparison under all rotations keeps only degree one.
- [Identity theorem for holomorphic maps](../holomorphic-identity-on-connected-comple.md): local linearity near zero determines the map on the connected domain.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §1.5, Corollary 1.5.2 and proof, p. 39.

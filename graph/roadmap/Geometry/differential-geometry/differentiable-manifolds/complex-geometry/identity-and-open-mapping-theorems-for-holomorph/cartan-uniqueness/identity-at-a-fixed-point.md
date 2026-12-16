# Identity at a fixed point with identity differential

Let $U\subseteq\mathbb C^n$ be a bounded domain (nonempty, connected and open), and let $f:U\to U$ be holomorphic. If $f(a)=a$ and its complex differential $Df(a)$ is the identity on $\mathbb C^n$ at some $a\in U$, then $f(z)=z$ throughout $U$. No inverse for $f$ is assumed.

## Depends on

- [Fréchet derivative at a point](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Topological space](../../../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Holomorphic maps of several complex variables are analytic](../../../../../../Analysis/complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md): gives the analytic expansion at the fixed point.
- [Taylor Homogeneous Part](../../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/taylor-homogeneous-part.md): after translating the fixed point to zero, single out the first nonzero term beyond degree one, componentwise.
- [Cauchy estimates for Taylor coefficients](../../../../../../Analysis/complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-div-factorial-le.md): An alternative ball estimate: boundedness of the iterates on one closed ball bounds each fixed Taylor degree independently of the iterate. Lebl uses polydisc estimates; scalar Proposition 1.2.2 applies to each component.
- [Eventually has Sum taylor Coeff](../../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/eventually-has-sum-taylor-coeff.md): the coefficient expansion represents each component near the fixed point.
- [Identity theorem for holomorphic maps](../holomorphic-identity-on-connected-comple.md): extend the resulting local equality to the connected domain.

## Expansion

Attach the computation that the lowest nonzero nonlinear homogeneous term of the $j$-th iterate is $j$ times that term of $f$, used with the Cauchy bounds in Theorem 1.5.1, p. 38.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §1.5, Theorem 1.5.1 and proof, pp. 37–38, including the first nonlinear coefficient of each iterate. The vector-valued Cauchy estimate is posed as an exercise in Exercise 1.5.2, p. 38; the footnote on p. 37 also permits scalar Proposition 1.2.2, p. 22, componentwise.

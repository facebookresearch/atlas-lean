# Identity at a fixed point with identity differential

Let $U\subseteq\mathbb C^n$ be a bounded domain (nonempty, connected and open), and let $f:U\to U$ be holomorphic. If $f(a)=a$ and its complex differential $Df(a)$ is the identity on $\mathbb C^n$ at some $a\in U$, then $f(z)=z$ throughout $U$. No inverse for $f$ is assumed.

## Depends on

- [Fréchet derivative at a point](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Connected space](../../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Topological space](../../../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Taylor Homogeneous Part](../../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/taylor-homogeneous-part.md): after translating the fixed point to zero, single out the first nonzero term beyond degree one, componentwise.
- [Cauchy estimates for Taylor coefficients](../../../../../../Analysis/complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-div-factorial-le.md): boundedness of the domain gives a common bound on all iterates on a fixed closed ball about the point, hence a bound on each fixed Taylor degree independent of the iteration count.
- [Eventually has Sum taylor Coeff](../../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/eventually-has-sum-taylor-coeff.md): the coefficient expansion represents each component near the fixed point.
- [Identity theorem for holomorphic maps](../holomorphic-identity-on-connected-comple.md): extend the resulting local equality to the connected domain.

## Expansion

Attach the computation that the lowest nonzero nonlinear homogeneous term of the $j$-th iterate is $j$ times that term of $f$, used with the Cauchy bounds in Theorem 1.5.1, p. 38.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §1.5, Theorem 1.5.1, pp. 37–38.

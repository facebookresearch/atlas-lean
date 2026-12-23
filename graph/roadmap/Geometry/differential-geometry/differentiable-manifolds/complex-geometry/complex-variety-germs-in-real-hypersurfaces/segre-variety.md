# Segre variety of a real-analytic hypersurface

Let $U\subseteq\mathbb C^n$ be a connected open neighborhood of a point $p$ of a real-analytic hypersurface $M$. Let $r:U\to\mathbb R$ be real-analytic with zero set $M\cap U$ and with $dr\ne 0$ on that set. Write $U^*=\{\bar z:z\in U\}$, using coordinatewise conjugation.

Suppose the Taylor series of $r$ at $p$, with $z$ and $\bar z$ treated as independent variables $z$ and $\zeta$, gives a holomorphic function $R$ on $U\times U^*$ with $R(z,\bar z)=r(z)$. Take $U$ small enough that the complexified hypersurface

$$\mathcal M=\{(z,\zeta)\in U\times U^*:R(z,\zeta)=0\}$$

is connected and $dR$ is nonzero on $\mathcal M$.

For any $q\in U$, not necessarily in $M$, the **Segre variety** with parameter $q$ is the following subset of the fixed domain $U$:

$$\Sigma_q(U,r)=\{z\in U:R(z,\bar q)=0\}=\{z\in U:(z,\bar q)\in\mathcal M\}.$$

## Depends on

- [Local defining function](../../../curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/is-local-defining-function.md)
- [Real-analytic functions on open subsets of $\mathbb R^n$](../../../../../Analysis/potential-theory/regularity-of-harmonic-functions/real-analytic-function.md): use the real and imaginary coordinates on $U$.
- [Local polarization of a real-analytic defining function](polarization-of-a-real-analytic-defining-function.md): the second argument of $R$ is fixed at $\bar q$ while the first varies over $U$.
- [Connected sets](../../../../../Topology/general-topology/connectedness/connected-sets/connected-sets.md)
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): $dr$ is a real differential and $dR$ is a complex differential.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=198), v4.5 (December 9, 2026), §6.8, setup and definition of $\Sigma_q(U,r)$ at the foot of p. 198; the distinction between the representative and the germ is on p. 199.

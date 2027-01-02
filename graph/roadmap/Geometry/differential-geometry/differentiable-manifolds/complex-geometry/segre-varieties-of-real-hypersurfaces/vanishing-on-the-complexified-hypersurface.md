# Vanishing on the complexification of a real-analytic hypersurface

Let $M\subseteq\mathbb C^n$ be a real-analytic hypersurface, let $p\in M$, and let $(U,r)$ be an [admissible pair](segre-representative.md) at $p$. Let $R$ be the holomorphic function on $U\times U^*$ with $R(z,\bar z)=r(z)$ for $z\in U$, where $U^*=\{\bar z:z\in U\}$, and write

$$\mathcal M=\{(z,\zeta)\in U\times U^*:R(z,\zeta)=0\}.$$

Let $W\subseteq U\times U^*$ be an open neighborhood of $(p,\bar p)$, and let $G:W\to\mathbb C$ be holomorphic with $G(z,\bar z)=0$ for every $z\in M$ with $(z,\bar z)\in W$. Then:

1. there is an open neighborhood $W'\subseteq W$ of $(p,\bar p)$ such that $G=0$ on $\mathcal M\cap W'$;
2. if $W=U\times U^*$, then $G=0$ on all of $\mathcal M$.

The hypothesis concerns only the points $(z,\bar z)$ with $z\in M$, not an open subset of $\mathcal M$.

## Depends on

- [Segre variety from a local complexified defining function](segre-representative.md): admissible pairs; in particular $\mathcal M$ is connected and $dR$ is nonzero on it.
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphic functions.
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Inverse function theorem as a statement about local diffeomorphisms of normed spaces](../../diffeomorphisms-and-local-diffeomorphisms/is-local-diffeomorph-at-2.md): over $\mathbb R$ and over $\mathbb C$.
- [Analytic At of differentiable On of mem nhds](../../../../../Analysis/complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-at-of-differentiable-on-of-mem.md)
- [Eventually Eq zero of taylor Coeff eq zero](../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/eventually-eq-zero-of-taylor-coeff-eq-ze.md)
- [Identity theorem for holomorphic maps](../identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md)

## Sources

- Jiří Lebl, *Tasty Bits of Several Complex Variables*, v4.5 (December 9, 2026), §6.8, pp. 198–199, for admissible pairs, and §3.2, Proposition 3.2.8, p. 113, for a vanishing assertion on the complexification (not read; unverified).
- The statement in this form and its proof are derived here.
